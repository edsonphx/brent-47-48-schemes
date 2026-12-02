import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.BigOperators
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact ideal elimination and divided residual closure.
These lemmas are all-orders statements in the given ring. A Jacobian rank
alone cannot be used as an ideal membership hypothesis. -/
namespace Brent.Paper2.Closure
open scoped BigOperators

section Ring
variable {R : Type*} [CommRing R]

def equationsIdeal {ι : Type*} (f : ι → R) : Ideal R := Ideal.span (Set.range f)

theorem mem_equationsIdeal {ι : Type*} (f : ι → R) (i : ι) :
    f i ∈ equationsIdeal f := Ideal.subset_span ⟨i,rfl⟩

theorem matrix_combination_mem {ι κ : Type*} [Fintype κ]
    (I : Ideal R) (v : κ → R) (M : Matrix ι κ R)
    (hv : ∀ k, v k ∈ I) (i : ι) : M.mulVec v i ∈ I := by
  simp only [Matrix.mulVec,dotProduct]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)

theorem mulVec_zero_of_unit_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (hdet : IsUnit M.det) (v : ι → R)
    (h : M.mulVec v = 0) : v = 0 := by
  obtain ⟨u,hu⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hdet
  have hleft : (↑u⁻¹ : Matrix ι ι R)*M = 1 := by rw [← hu]; simp
  have h' := congrArg (fun w : ι → R => (↑u⁻¹ : Matrix ι ι R).mulVec w) h
  dsimp only at h'
  rw [Matrix.mulVec_mulVec,hleft,Matrix.one_mulVec,Matrix.mulVec_zero] at h'
  exact h'

/-- A unit projected normal matrix eliminates the normal variables in the
actual residual ideal, over a ring rather than merely its residue field. -/
theorem normal_mem_of_projected_residual {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (f : κ → R) (n : ι → R)
    (P : Matrix ι κ R) (D : Matrix ι ι R)
    (hdet : IsUnit D.det) (hproj : P.mulVec f = D.mulVec n) :
    ∀ j, n j ∈ equationsIdeal f := by
  let I := equationsIdeal f
  let q := Ideal.Quotient.mk I
  have hf : ∀ j, q (f j) = 0 :=
    fun j => Ideal.Quotient.eq_zero_iff_mem.mpr (mem_equationsIdeal f j)
  have hD : IsUnit (D.map q).det := by
    simpa only [RingHom.map_det, RingHom.mapMatrix_apply] using hdet.map q
  have hzero : (D.map q).mulVec (fun j => q (n j)) = 0 := by
    funext j
    have h := congrArg q (congrFun hproj j)
    simp only [Matrix.mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply] at h ⊢
    rw [← h]
    simp [hf]
  have hn := mulVec_zero_of_unit_det (D.map q) hD _ hzero
  intro j
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hn j)

/-- The off-shell embedding and its left inverse are sufficient once normals
are in the ideal. The hypotheses are residual identities modulo the normal
ideal, not numerical equalities at the marked point. -/
theorem ambient_ideal_eq {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    (f : κ → R) (n : ι → R) (c : μ → R)
    (E : Matrix κ μ R) (L : Matrix μ κ R)
    (hn : ∀ j, n j ∈ equationsIdeal f)
    (hemb : ∀ j, f j-E.mulVec c j ∈ equationsIdeal n)
    (hleft : ∀ j, c j-L.mulVec f j ∈ equationsIdeal n) :
    equationsIdeal f = equationsIdeal n ⊔ equationsIdeal c := by
  have hn' : equationsIdeal n ≤ equationsIdeal f :=
    Ideal.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hn j)
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have h1 : f j-E.mulVec c j ∈ equationsIdeal n ⊔ equationsIdeal c :=
      Ideal.mem_sup_left (hemb j)
    have h2 : E.mulVec c j ∈ equationsIdeal n ⊔ equationsIdeal c :=
      matrix_combination_mem _ _ _ (fun l => Ideal.mem_sup_right (mem_equationsIdeal c l)) j
    simpa using Ideal.add_mem _ h1 h2
  · refine sup_le hn' (Ideal.span_le.mpr ?_)
    rintro _ ⟨j,rfl⟩
    have h1 := hn' (hleft j)
    have h2 := matrix_combination_mem (equationsIdeal f) f L (mem_equationsIdeal f) j
    simpa using Ideal.add_mem _ h1 h2

/-- An injective family map from the pivot quotient transfers all additional
equations into the selected ideal. -/
theorem membership_of_injective_family {S : Type*} [CommRing S] {ι : Type*}
    (p : ι → R) (φ : (R ⧸ equationsIdeal p) →+* S)
    (hinj : Function.Injective φ) (f : R)
    (hf : φ (Ideal.Quotient.mk _ f) = 0) : f ∈ equationsIdeal p := by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hinj
  simpa using hf

/-- If a surjection from a smooth parameter ring becomes injective after
composition with a family, that family is injective on the pivot quotient. -/
theorem injective_family_of_parameter_equiv {P S T : Type*}
    [CommRing P] [CommRing S] [CommRing T]
    (a : P →+* S) (b : S →+* T) (ha : Function.Surjective a)
    (hab : Function.Injective (b.comp a)) : Function.Injective b := by
  intro x y hxy
  obtain ⟨u,rfl⟩ := ha x
  obtain ⟨v,rfl⟩ := ha y
  exact congrArg a (hab hxy)

/-- A divided residual lies in the principal ideal exactly when it vanishes
on the scheme-theoretic divisor. -/
theorem exists_divided_residual (h g : R)
    (hz : Ideal.Quotient.mk (Ideal.span {h}) g = 0) :
    ∃ e : R, g = h*e := by
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)

end Ring

section Divided
variable {R : Type*} [CommRing R] [IsDomain R]

/-- Substituting exact ideal membership into f=h H e and cancelling the
regular parameter yields the stacked residual coefficient system. -/
theorem divided_membership {m r s : Nat}
    (h : R) (hh : h ≠ 0) (f : Fin m → R) (e : Fin r → R)
    (H : Matrix (Fin m) (Fin r) R) (L : Matrix (Fin m) (Fin s) R)
    (sel : Fin s → Fin m)
    (hform : ∀ i, f i = h * H.mulVec e i)
    (hmem : ∀ i, f i = L.mulVec (fun j => f (sel j)) i) :
    (H-L*H.submatrix sel id).mulVec e = 0 := by
  funext i
  have h' := hmem i
  simp only [hform,Matrix.mulVec,dotProduct] at h'
  have heq : H.mulVec e i = L.mulVec (fun j => H.mulVec e (sel j)) i := by
    apply mul_left_cancel₀ hh
    simpa [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm,mul_assoc] using h'
  have hmatrix : (L*H.submatrix sel id).mulVec e i =
      L.mulVec (fun j => H.mulVec e (sel j)) i := by
    rw [← Matrix.mulVec_mulVec]
    rfl
  simp only [Matrix.sub_mulVec,Pi.sub_apply,hmatrix,heq,sub_self,Pi.zero_apply]

/-- All 84 residuals vanish if the stacked equations have one unit square
minor. This is exact elimination, not a first-order conclusion. -/
theorem close_residuals {m r : Nat}
    (h : R) (g e : Fin r → R) (Q : Matrix (Fin m) (Fin r) R)
    (sel : Fin r → Fin m)
    (hg : ∀ i, g i = h*e i) (he : Q.mulVec e = 0)
    (hu : IsUnit (Q.submatrix sel id).det) :
    e = 0 ∧ g = 0 := by
  have hs : (Q.submatrix sel id).mulVec e = 0 := by
    funext i
    simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun he (sel i)
  have hzero := mulVec_zero_of_unit_det _ hu _ hs
  refine ⟨hzero,?_⟩
  funext i
  simp [hg,hzero]

end Divided
end Brent.Paper2.Closure
