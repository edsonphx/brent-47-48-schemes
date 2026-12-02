import Brent.Paper2.Geometry.OrderedEtaleCover
import Brent.Paper2.Spectral.CompleteEigenframe
import Brent.Paper2.Spectral.SplitRoots

/-! The actual marked localization of the ordered algebraic root tower
splits the characteristic polynomial, has unit root differences, and
admits the prescribed ordered eigenframe. This does not replace the
aggregate local ring by a power series ring of assumed dimension. -/
namespace Brent.Paper2.Geometry.LocalSpectralRecovery
open Polynomial OrderedEtaleCover AffinePrimeImage
open Spectral RootPolynomial

section Residue
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

noncomputable def residue (ρ : A →ₐ[k] k) :
    Localization.AtPrime (mark ρ) →+* k :=
  IsLocalization.lift (M := (mark ρ).primeCompl)
    (g := ρ.toRingHom) (fun s => isUnit_iff_ne_zero.mpr s.2)

@[simp] theorem residue_base (ρ : A →ₐ[k] k) (a : A) :
    residue ρ (algebraMap A (Localization.AtPrime (mark ρ)) a)=ρ a :=
  IsLocalization.lift_eq _ _

theorem unit_of_residue (ρ : A →ₐ[k] k)
    (x : Localization.AtPrime (mark ρ)) (hx : IsUnit (residue ρ x)) :
    IsUnit x := by
  obtain ⟨⟨a,s⟩,rfl⟩ := IsLocalization.mk'_surjective (mark ρ).primeCompl x
  have hh := congrArg (residue ρ)
    (IsLocalization.mk'_spec (Localization.AtPrime (mark ρ)) a s)
  rw [map_mul,residue_base,residue_base] at hh
  have ha : ρ a ≠ 0 := by
    rw [← hh]
    exact mul_ne_zero hx.ne_zero s.2
  have hu := IsLocalization.map_units (Localization.AtPrime (mark ρ))
    (⟨a,ha⟩ : (mark ρ).primeCompl)
  rw [← IsLocalization.mk'_spec (Localization.AtPrime (mark ρ)) a s] at hu
  exact isUnit_of_mul_isUnit_left hu

end Residue

section Tower
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {ρ : A →ₐ[k] k} {p : Polynomial A} {n : Nat} {μ : Fin n → k}
variable (t : Tower ρ p n μ)

noncomputable abbrev Local := Localization.AtPrime (mark t.residue)

noncomputable def base : A →+* Local t :=
  (algebraMap t.B (Local t)).comp t.base.toRingHom

noncomputable def roots : Fin n → Local t :=
  fun i => algebraMap t.B (Local t) (t.roots i)

@[simp] theorem root_mark (i : Fin n) : residue t.residue (roots t i)=μ i := by
  rw [roots,residue_base,t.root_mark]

@[simp] theorem base_mark (x : A) : residue t.residue (base t x)=ρ x := by
  rw [base,RingHom.comp_apply,residue_base]
  exact DFunLike.congr_fun t.residue_base x

theorem root_eval (i : Fin n) :
    (p.map (base t)).eval (roots t i)=0 := by
  rw [Polynomial.eval_map]
  unfold base roots
  rw [← Polynomial.hom_eval₂]
  simpa only [map_zero] using
    congrArg (algebraMap t.B (Local t)) (t.root_eq i)

theorem separation (hμ : Function.Injective μ) (i j : Fin n) (hij : i≠j) :
    IsUnit (roots t i-roots t j) := by
  apply unit_of_residue t.residue
  rw [map_sub,root_mark,root_mark]
  exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hμ h)))

theorem split_charpoly (hp : p.Monic) (hd : p.natDegree=n)
    (hμ : Function.Injective μ) :
    p.map (base t)=split (roots t) := by
  apply SplitRoots.eq_split
  · exact hp.map _
  · rw [hp.natDegree_map,hd,Fintype.card_fin]
  · exact separation t hμ
  · exact root_eval t

/-- Strict contractions survive localization of the root tower.
This is essential: equality of dimensions alone does not suffice to
transfer chains through the recovered ordered factors. -/
theorem strict_base_comap :
    StrictMono (PrimeSpectrum.comap (base t)) := by
  have hloc : StrictMono (PrimeSpectrum.comap (algebraMap t.B (Local t))) := by
    apply Monotone.strictMono_of_injective
    · intro x y h
      exact Ideal.comap_mono h
    · intro x y h
      apply PrimeSpectrum.ext
      have h' := congrArg PrimeSpectrum.asIdeal h
      simp only [PrimeSpectrum.comap_asIdeal] at h'
      have hh := congrArg (Ideal.map (algebraMap t.B (Local t))) h'
      simpa only [IsLocalization.map_comap (mark t.residue).primeCompl
        (Local t)] using hh
  intro x y h
  rw [base,PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply]
  exact t.strict_comap (hloc h)

end Tower

section Frame
variable {R k I : Type} [CommRing R] [Field k] [Fintype I] [DecidableEq I]

/-- The eigenframe construction only requires the residue map and
unit reflection, and works in the localized root tower itself. -/
theorem frame_of_split (ρ : R →+* k) (f : k →+* R)
    (hf : ∀ c,ρ (f c)=c) (hu : ∀ x,IsUnit (ρ x) → IsUnit x)
    (G : Matrix I I R) (G₀ : Matrix I I k)
    (B₀ : (Matrix I I k)ˣ) (μ : I → k) (roots : I → R)
    (hred : G.map ρ=G₀)
    (hdiag : (↑B₀⁻¹ : Matrix I I k)*G₀*(B₀ : Matrix I I k)=Matrix.diagonal μ)
    (hroots : ∀ i,ρ (roots i)=μ i) (hsep : ∀ i j,i≠j → IsUnit (roots i-roots j))
    (hann : Polynomial.aeval G (split roots)=0) :
    ∃ B : (Matrix I I R)ˣ,
      (B : Matrix I I R).map ρ=(B₀ : Matrix I I k) ∧
      (↑B⁻¹ : Matrix I I R)*G*(B : Matrix I I R)=Matrix.diagonal roots := by
  classical
  let d (i : I) := (omitted_eval_isUnit roots hsep i).unit
  let P (i : I) := operatorProjector G roots i (d i)
  let Bmark := (B₀ : Matrix I I k).map f
  have hBmark : Bmark.map ρ=(B₀ : Matrix I I k) := by
    ext i j
    simp [Bmark,hf]
  have hP : ∀ i,(P i).map ρ=Projectors.projector B₀ i := by
    intro i
    exact ProjectorReduction.reduces_to_ordered ρ G G₀ B₀ roots μ i
      (d i) hred hroots (omitted_eval_isUnit roots hsep i).unit_spec hdiag
  have hPe : ∀ i,G*P i=roots i • P i := by
    intro i
    rw [Algebra.smul_def]
    exact operator_eigen G roots i (d i) hann
  have hunit : IsUnit (Eigenframe.basis P Bmark) :=
    Eigenframe.basis_isUnit_of_reduction ρ hu P Bmark B₀ hP hBmark
  let B := hunit.unit
  have hB : (B : Matrix I I R)=Eigenframe.basis P Bmark := hunit.unit_spec
  refine ⟨B,?_,?_⟩
  · rw [hB]
    exact Eigenframe.basis_reduction ρ P Bmark B₀ hP hBmark
  · apply Eigenframe.diagonalize_basis
    rw [hB]
    exact Eigenframe.basis_eigen G Bmark roots P hPe

end Frame

section MatrixCover
variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

/-- The algebraic ordered spectral chart of an arbitrary matrix
with the given simple rational marked eigenframe. The extension
preserves the actual local Krull dimension by the root tower theorem. -/
theorem exists_matrix_cover (ρ : A →ₐ[k] k) (n : Nat)
    (G : Matrix (Fin n) (Fin n) A)
    (B₀ : (Matrix (Fin n) (Fin n) k)ˣ) (μ : Fin n → k)
    (hμ : Function.Injective μ)
    (hdiag : (↑B₀⁻¹ : Matrix (Fin n) (Fin n) k)*G.map ρ.toRingHom*
      (B₀ : Matrix (Fin n) (Fin n) k)=Matrix.diagonal μ) :
    ∃ t : Tower ρ G.charpoly n μ,
      ∃ B : (Matrix (Fin n) (Fin n) (Local t))ˣ,
        (B : Matrix (Fin n) (Fin n) (Local t)).map (residue t.residue)=
          (B₀ : Matrix (Fin n) (Fin n) k) ∧
        (↑B⁻¹ : Matrix (Fin n) (Fin n) (Local t))*G.map (base t)*
          (B : Matrix (Fin n) (Fin n) (Local t))=Matrix.diagonal (roots t) := by
  classical
  letI : Nontrivial A := ρ.toRingHom.domain_nontrivial
  have hpoly : G.charpoly.map ρ.toRingHom=split μ := by
    rw [← Matrix.charpoly_map]
    exact CharpolyLift.marked_charpoly _ B₀ μ hdiag
  have hr (i : Fin n) : G.charpoly.eval₂ ρ (μ i)=0 := by
    change G.charpoly.eval₂ ρ.toRingHom (μ i)=0
    rw [← Polynomial.eval_map,hpoly,← omitted_factor μ i,Polynomial.eval_mul]
    simp
  obtain ⟨t⟩ := exists_tower ρ G.charpoly G.charpoly_monic n μ hr
  let G' := G.map (base t)
  have hG : G'.map (residue t.residue)=G.map ρ.toRingHom := by
    ext i j
    exact base_mark t (G i j)
  have hs : G'.charpoly=split (roots t) := by
    change (G.map (base t)).charpoly=split (roots t)
    rw [Matrix.charpoly_map]
    exact split_charpoly t G.charpoly_monic (by simp) hμ
  have hann : Polynomial.aeval G' (split (roots t))=0 := by
    rw [← hs]
    exact Matrix.aeval_self_charpoly G'
  obtain ⟨B,hB,hD⟩ := frame_of_split (residue t.residue)
    ((base t).comp (algebraMap k A)) (by intro c; simp)
    (unit_of_residue t.residue) G' (G.map ρ.toRingHom) B₀ μ (roots t)
    hG hdiag (root_mark t) (separation t hμ) hann
  exact ⟨t,B,hB,hD⟩

end MatrixCover
end Brent.Paper2.Geometry.LocalSpectralRecovery
