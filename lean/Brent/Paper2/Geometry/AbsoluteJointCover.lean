import Brent.Paper2.Geometry.AbsoluteMarkedSpectra

/-! Simultaneous ordered root cover for the two actual aggregate
generators. Both frames live in one marked local ring, with strict
prime contraction to the absolute image and its actual dimension
lower bound. This avoids combining two unrelated local extensions. -/
namespace Brent.Paper2.Geometry.AbsoluteJointCover
open scoped BigOperators
open Polynomial OrderedEtaleCover LocalSpectralRecovery
open AbsoluteMarkedSpectra AffinePrimeImage
open Spectral RootPolynomial
noncomputable section

variable (hr : Residual.ActualPhysicalClosure.ReceivingCompatible)

structure Cover where
  R : Type
  [ring : CommRing R]
  f : A →+* R
  residue : R →+* Rat
  residue_base : ∀ x, residue (f x)=rho hr x
  reflect : ∀ x, IsUnit (residue x) → IsUnit x
  roots : Fin 2 → Fin 8 → R
  root_mark : ∀ g i, residue (roots g i)=mu g i
  separated : ∀ g i j, i≠j → IsUnit (roots g i-roots g j)
  frame : Fin 2 → (M R)ˣ
  frame_mark : ∀ g,(frame g : M R).map residue=(eigenUnit g : M Rat)
  diagonalize : ∀ g,(↑(frame g)⁻¹ : M R)*(generator g).map f*
    (frame g : M R)=Matrix.diagonal (roots g)
  strict : StrictMono (PrimeSpectrum.comap f)
  dimension : (9 : WithBot ℕ∞) ≤ ringKrullDim R

attribute [instance] Cover.ring

theorem exists_cover : Nonempty (Cover hr) := by
  classical
  obtain ⟨t₀, B₀, hB₀, hd₀, hdim₀⟩ := exists_ordered_cover hr 0
  let G₁ : M t₀.B := (generator 1).map t₀.base.toRingHom
  have hG₁ : G₁.map t₀.residue.toRingHom=(generator 1).map (rho hr).toRingHom := by
    ext i j
    change t₀.residue (t₀.base (generator 1 i j))=rho hr (generator 1 i j)
    exact DFunLike.congr_fun t₀.residue_base _
  obtain ⟨t₁,B₁,hB₁,hd₁⟩ := exists_matrix_cover t₀.residue 8 G₁
    (eigenUnit 1) (mu 1) (roots_distinct 1) (by rw [hG₁]; exact diagonal_mark hr 1)
  let R := Local t₁
  let f : A →+* R := (base t₁).comp t₀.base.toRingHom
  let ρ : R →+* Rat := residue t₁.residue
  have hf (x : A) : ρ (f x)=rho hr x := by
    change residue t₁.residue (base t₁ (t₀.base x))=rho hr x
    rw [base_mark]
    exact DFunLike.congr_fun t₀.residue_base x
  let λ₀ : Fin 8 → R := base t₁ ∘ t₀.roots
  have hλ₀ (i : Fin 8) : ρ (λ₀ i)=mu 0 i := by
    change residue t₁.residue (base t₁ (t₀.roots i))=mu 0 i
    rw [base_mark,t₀.root_mark]
  have hsep₀ (i j : Fin 8) (hij : i≠j) : IsUnit (λ₀ i-λ₀ j) := by
    apply unit_of_residue t₁.residue
    rw [map_sub,hλ₀,hλ₀]
    exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun e => hij (roots_distinct 0 e)))
  have hroot₀ (i : Fin 8) :
      ((generator 0).charpoly.map f).eval (λ₀ i)=0 := by
    rw [Polynomial.eval_map]
    change (generator 0).charpoly.eval₂ ((base t₁).comp t₀.base.toRingHom)
      (base t₁ (t₀.roots i))=0
    rw [← Polynomial.hom_eval₂,t₀.root_eq,map_zero]
  have hsplit₀ : ((generator 0).map f).charpoly=split λ₀ := by
    rw [Matrix.charpoly_map]
    apply SplitRoots.eq_split
    · exact (generator 0).charpoly_monic.map _
    · rw [(generator 0).charpoly_monic.natDegree_map]
      simp
    · exact hsep₀
    · exact hroot₀
  have hred₀ : ((generator 0).map f).map ρ=genMark 0 := by
    rw [← generator_mark hr 0]
    ext i j
    exact hf _
  obtain ⟨U₀,hU₀,hu₀⟩ := frame_of_split ρ
    (f.comp (algebraMap Rat A)) (by intro c; rw [RingHom.comp_apply,hf]; simp)
    (unit_of_residue t₁.residue) ((generator 0).map f) (genMark 0)
    (eigenUnit 0) (mu 0) λ₀ hred₀
    (by rw [← generator_mark hr 0]; exact diagonal_mark hr 0)
    hλ₀ hsep₀ (by rw [← hsplit₀]; exact Matrix.aeval_self_charpoly _)
  have hG₁f : G₁.map (base t₁)=(generator 1).map f := by
    ext i j
    rfl
  let λ : Fin 2 → Fin 8 → R := fun g => if g=0 then λ₀ else roots t₁
  let U : Fin 2 → (M R)ˣ := fun g => if g=0 then U₀ else B₁
  refine ⟨⟨R,inferInstance,f,ρ,hf,unit_of_residue t₁.residue,
    λ,?_,?_,U,?_,?_,?_,?_⟩⟩
  · intro g i
    fin_cases g
    · exact hλ₀ i
    · exact root_mark t₁ i
  · intro g i j hij
    fin_cases g
    · exact hsep₀ i j hij
    · exact separation t₁ (roots_distinct 1) i j hij
  · intro g
    fin_cases g
    · exact hU₀
    · exact hB₁
  · intro g
    fin_cases g
    · exact hu₀
    · change (↑B₁⁻¹ : M R)*(generator 1).map f*(B₁ : M R)=
          Matrix.diagonal (roots t₁)
      rw [← hG₁f]
      exact hd₁
  · intro x y h
    change PrimeSpectrum.comap ((base t₁).comp t₀.base.toRingHom) x <
      PrimeSpectrum.comap ((base t₁).comp t₀.base.toRingHom) y
    rw [PrimeSpectrum.comap_comp_apply,PrimeSpectrum.comap_comp_apply]
    exact t₀.strict_comap (strict_base_comap t₁ h)
  · change (9 : WithBot ℕ∞) ≤ ringKrullDim (Local t₁)
    have hdim : ringKrullDim (Local t₁)=ringKrullDim (Local t₀) := t₁.dim_eq
    rw [hdim]
    exact hdim₀

/-- Both exact unit references lift to the same cover. -/
theorem reference_unit (c : Cover hr) (g : Fin 2) :
    IsUnit ((ref g).map c.f) := by
  apply Matrix.isUnit_iff_isUnit_det.mpr
  apply c.reflect
  have he : ((ref g).map c.f).map c.residue=refMark g := by
    rw [← ref_mark hr g]
    ext i j
    exact c.residue_base _
  rw [RingHom.map_det,RingHom.mapMatrix_apply,he]
  exact isUnit_iff_ne_zero.mpr (refMark_det g)

end
end Brent.Paper2.Geometry.AbsoluteJointCover
