import Brent.Paper2.Residual.GradedSpectralCoordinates
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! Recover the original cyclic row and reference units from the two
original four-column row bases. The permutation retains the order within
each parity and exposes the transposes of the existing `rowBasis` blocks.
No inverse of the reference or additional cyclicity hypothesis is used.
-/
namespace Brent.Paper2.Residual.GradedKrylovReconstruction
open RelativeSpectralCoordinates

variable {F : Type*} [CommRing F]

private def parityOrder : Equiv.Perm (Fin 8) where
  toFun := ![0,2,4,6,1,3,5,7]
  invFun := ![0,4,1,5,2,6,3,7]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The two original row-basis units assemble into the original
reference-weighted Krylov matrix, with no prior unit assumption on
either of its factors. -/
theorem product_isUnit_of_rowBasis (G R : M F)
    (hG : Graded 1 G) (hR : Graded 0 R)
    (hbasis : ∀ e : Fin 2, IsUnit (rowBasis G R e)) :
    IsUnit (krylov G*R) := by
  let P := krylov G*R
  have hs : ∀ i j : Fin 8, i.val%2≠j.val/4 → P i j=0 := by
    intro i j hij
    change (G^i.val*R) 0 j=0
    apply graded_mul (graded_pow G hG i.val) hR 0 j
    have hj := j.isLt
    omega
  let rows : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv.trans parityOrder
  let cols : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have he : P.submatrix rows cols=
      Matrix.fromBlocks (rowBasis G R 0).transpose 0 0
        (rowBasis G R 1).transpose := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> fin_cases j <;> exact hs _ _ (by decide)
    · fin_cases i <;> fin_cases j <;> exact hs _ _ (by decide)
    · fin_cases i <;> fin_cases j <;> rfl
  apply (Matrix.isUnit_submatrix_equiv rows cols).mp
  rw [he]
  exact Matrix.isUnit_fromBlocks_zero₂₁.mpr
    ⟨(Matrix.isUnit_transpose _).mpr (hbasis 0),
      (Matrix.isUnit_transpose _).mpr (hbasis 1)⟩

/-- Both original factors are units. The scalar determinant argument
works over any commutative ring and does not assume the reference
matrix already has an inverse. -/
theorem factors_isUnit_of_rowBasis (G R : M F)
    (hG : Graded 1 G) (hR : Graded 0 R)
    (hbasis : ∀ e : Fin 2, IsUnit (rowBasis G R e)) :
    IsUnit (krylov G) ∧ IsUnit R := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp
    (product_isUnit_of_rowBasis G R hG hR hbasis)
  rw [Matrix.det_mul] at hd
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_of_mul_isUnit_left hd),
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_of_mul_isUnit_right hd)⟩

end Brent.Paper2.Residual.GradedKrylovReconstruction
