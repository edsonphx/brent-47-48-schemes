import Brent.Paper2.Spectral.CanonicalTargets
import Mathlib.Data.Matrix.Block

/-! Equality transport for canonical target normalization.

The reference inverse is certified once at the level of its two 4×4 blocks.
A polynomial scaled-product certificate can then identify a normalized target
without expanding any adjugate or determinant in the original pencil.
-/

namespace Brent.Paper2.Spectral.CanonicalTargets
variable {K : Type*} [Field K]

private theorem reindex_reference (reference : M (K := K))
    (hzero : ∀ i j : Fin 8, i.val / 4 ≠ j.val / 4 → reference i j = 0) :
    reference.submatrix (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) finSumFinEquiv =
      Matrix.fromBlocks (gradeBlock reference 0) 0 0 (gradeBlock reference 1) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> exact hzero _ _ (by decide)
  · fin_cases i <;> fin_cases j <;> exact hzero _ _ (by decide)
  · fin_cases i <;> fin_cases j <;> rfl

private theorem reindex_evenInverse (reference : M (K := K)) :
    (evenInverse reference).submatrix
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) finSumFinEquiv =
      Matrix.fromBlocks (inverseBlock (gradeBlock reference 0)) 0 0
        (inverseBlock (gradeBlock reference 1)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;> rfl

/-- The existing block inverse is a right inverse for a block diagonal reference. -/
theorem mul_evenInverse (reference : M (K := K))
    (hzero : ∀ i j : Fin 8, i.val / 4 ≠ j.val / 4 → reference i j = 0)
    (hdet : ∀ e : Fin 2, Nonlinear.SmallDet.det4 (gradeBlock reference e) ≠ 0) :
    reference * evenInverse reference = 1 := by
  have h0 : gradeBlock reference 0 * inverseBlock (gradeBlock reference 0) = 1 :=
    mul_eq_one_comm.mp (inverseBlock_left _ (hdet 0))
  have h1 : gradeBlock reference 1 * inverseBlock (gradeBlock reference 1) = 1 :=
    mul_eq_one_comm.mp (inverseBlock_left _ (hdet 1))
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have he : (reference * evenInverse reference).submatrix e e =
      (1 : M (K := K)).submatrix e e := by
    rw [← Matrix.submatrix_mul_equiv _ _ e e e,
      reindex_reference reference hzero, reindex_evenInverse]
    simp only [Matrix.fromBlocks_multiply, h0, h1, mul_zero, zero_mul,
      zero_add, add_zero, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  ext i j
  have hij := congrFun (congrFun he (e.symm i)) (e.symm j)
  change (reference * evenInverse reference) (e (e.symm i)) (e (e.symm j)) =
    (1 : M (K := K)) (e (e.symm i)) (e (e.symm j)) at hij
  rw [e.apply_symm_apply, e.apply_symm_apply] at hij
  exact hij

/-- Transport a scaled polynomial product through the certified reference inverse. -/
theorem evenInverse_scaled_product (reference target numerator : M (K := K))
    (d : K) (hprod : numerator * reference = d • target)
    (hzero : ∀ i j : Fin 8, i.val / 4 ≠ j.val / 4 → reference i j = 0)
    (hdet : ∀ e : Fin 2, Nonlinear.SmallDet.det4 (gradeBlock reference e) ≠ 0)
    (hd : d ≠ 0) :
    target * evenInverse reference = d⁻¹ • numerator := by
  have hright := mul_evenInverse reference hzero hdet
  have h := congrArg (fun N : M (K := K) => d⁻¹ • (N * evenInverse reference)) hprod
  simpa only [Matrix.smul_mul, mul_assoc, hright, mul_one,
    smul_smul, inv_mul_cancel₀ hd, one_smul] using h.symm

/-- Every canonical reference respects the original two-block grading. -/
theorem reference_off_blocks (A T s r : K) (g : Fin 5)
    (i j : Fin 8) (h : i.val / 4 ≠ j.val / 4) :
    target A T s r g 0 i j = 0 := by
  fin_cases g <;> fin_cases i <;> fin_cases j <;> norm_num at h <;>
    simp [target, alternate, allSlices, H, E, colOrder]

/-- A scaled-product certificate gives the original normalized target exactly. -/
theorem normalized_eq_of_scaled_product (A T s r : K) (g : Fin 5) (h : Fin 3)
    (numerator : M (K := K)) (d : K)
    (hu : unitOpen A T s r g) (hd : d ≠ 0)
    (hprod : numerator * target A T s r g 0 = d • target A T s r g h.succ) :
    normalized A T s r g h = d⁻¹ • numerator :=
  evenInverse_scaled_product _ _ _ d hprod (reference_off_blocks A T s r g) hu hd

end Brent.Paper2.Spectral.CanonicalTargets
