import Brent.Paper2.Nonlinear.Agent97SquareRows

/-! Agent 94. Four marked entries with a four-dimensional, rather
than eight-dimensional, left cofactor. The identity uses the actual
receiving cubic through the balanced reference cofactor. It does not
assert that the resulting four polynomial remainders vanish. -/
namespace Brent.Paper2.Nonlinear.Agent130MarkedRows
open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeReceivingRoot (actualSource actualInput block4)
open RelativeSpectralCoordinates (rowData)
open ActualReceiverRemainder (left left_nonzero iRef scalar scalar_nonzero ev eval_dvd)
open ActualReceiverAffine (cubic)
open ActualReceiverBlockCertificate (blockNumerator block_det_nonzero)
open Agent76FinalClosure (defect defect3_grade)
open Agent97SquareRows (q q_nonzero numerator_exact row_mul_reference_iff)
noncomputable section

abbrev M4 := Matrix (Fin 4) (Fin 4) K
abbrev P4 := Matrix (Fin 4) (Fin 4) (Polynomial K)

def leftBlock : M4 := Receiving.block left 0

theorem left_even : CubicBalance.even left :=
  CubicBalance.even_S actualSource actualInput RelativeActualPair.donor_det_nonzero

theorem leftBlock_nonzero : leftBlock.det ≠ 0 :=
  block_det_nonzero left left_even left_nonzero 0

/-- Project before multiplying by the left cofactor. All operations
in this expression after projection are on four-dimensional matrices. -/
def smallNumerator : P4 :=
  (leftBlock.adjugate.map (Polynomial.C : K →+* Polynomial K)) *
    block4 (blockNumerator 2 3) 0

def entry (j : Fin 4) : Polynomial K := smallNumerator 0 j

def smallWeight : K := (scalar 2 * (q * scalar 3)) * leftBlock.det

theorem smallWeight_nonzero : smallWeight ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero (scalar_nonzero 2) (mul_ne_zero q_nonzero (scalar_nonzero 3)))
    leftBlock_nonzero

/-- The exact original cubic-root evaluation, using only the upper
left cofactor. In particular no determinant of an eight-dimensional
left gauge is needed for these four entries. -/
theorem smallNumerator_eval :
    smallNumerator.map ev =
      smallWeight • Receiving.block (defect 3 * iRef) 0 := by
  have hc : (leftBlock.adjugate.map (Polynomial.C : K →+* Polynomial K)).map ev =
      leftBlock.adjugate := by
    ext i j
    simp [Matrix.map_apply, ev]
  have hb : (block4 (blockNumerator 2 3) 0).map ev =
      Receiving.block ((blockNumerator 2 3).map ev) 0 := rfl
  rw [smallNumerator, Matrix.map_mul, hc, hb, numerator_exact,
    CubicBalance.block_smul, CubicBalance.block_mul _ _ left_even,
    Matrix.mul_smul, ← mul_assoc]
  change (scalar 2 * (q * scalar 3)) •
      ((leftBlock.adjugate * leftBlock) *
        Receiving.block (defect 3 * iRef) 0) = _
  rw [Matrix.adjugate_mul, Matrix.smul_mul, one_mul, smul_smul] <;> rfl

theorem entry_eval (j : Fin 4) :
    ev (entry j) = smallWeight * rowData (defect 3 * iRef) 0 j := by
  have h := congrFun (congrFun smallNumerator_eval 0) j
  simpa only [entry, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    Receiving.block, rowData, Fin.val_zero, mul_zero, zero_add, add_zero] using h

/-- The four reduced polynomials are exactly equivalent to the
original marked row condition, not just sufficient at a sample. -/
theorem four_entries_iff :
    rowData (defect 3) 0 = 0 ↔ ∀ j : Fin 4, ev (entry j) = 0 := by
  rw [← row_mul_reference_iff _ 0 defect3_grade]
  constructor
  · intro h j
    rw [entry_eval, h, Pi.zero_apply, mul_zero]
  · intro h
    funext j
    have hj := h j
    rw [entry_eval] at hj
    exact (mul_eq_zero.mp hj).resolve_left smallWeight_nonzero

theorem row_of_four_divisibilities
    (h : ∀ j : Fin 4, cubic ∣ entry j) :
    rowData (defect 3) 0 = 0 :=
  four_entries_iff.mpr (fun j => eval_dvd _ (h j))

end
end Brent.Paper2.Nonlinear.Agent130MarkedRows
