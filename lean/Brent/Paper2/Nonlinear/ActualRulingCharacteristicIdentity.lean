import Brent.Paper2.Nonlinear.RulingCharacteristicIdentity
import Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization

/-! Cayley--Hamilton on the actual marked characteristic-zero field.

The physical ruling and donor matrix are unchanged. The defining ruling
matrix is a unit by its existing marked regularity certificate. The
normalized correction therefore satisfies an unconditional quadratic
matrix identity with an explicit linear multiplier; no new scalar
vanishing, commutation, or root hypothesis is introduced.
-/
namespace Brent.Paper2.Nonlinear.ActualRulingCharacteristicIdentity

open Residual Receiving
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase)
open RulingCharacteristicIdentity
open CubicBalance
open ActualAffineReceivingNormalization (qInv correction)
noncomputable section

theorem ruling_matrix_nonzero : (rulingMatrix movingBase).det ≠ 0 := by
  change (RelativeReceivingRoot.rulingMatrix movingBase (gauge movingBase)).det ≠ 0
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      RelativeReceivingRoot.rulingMatrix_regular
      RelativeReceivingRoot.rulingMatrix_anchor_nonzero)).ne_zero

/-- The exact characteristic/ruling identity at the original source. -/
theorem actual_ruling_identity :
    quadratic movingBase*correctedQuotient movingBase +
      numerator movingBase*linearFactor movingBase = 0 :=
  ruling_identity movingBase ruling_matrix_nonzero

theorem quadratic_binding : quadratic movingBase=block (Q movingBase) 0 := by
  simp only [quadratic, donorBlock, Q, cache_eq, block_sub,
    block_mul _ _ (even_X movingBase RelativeActualPair.donor_det_nonzero),
    block_smul, block_one, pow_two]

theorem qInv_even : even qInv :=
  even_inv (even_Q movingBase RelativeActualPair.donor_det_nonzero)
    ActualAffineReceivingNormalization.Q_nonzero

theorem block_inverse : block qInv 0*quadratic movingBase=1 := by
  rw [quadratic_binding]
  have h := congrArg (fun T : PhysicalSource.M8 (K:=K) => block T 0)
    ActualAffineReceivingNormalization.qInv_left
  simpa only [block_mul _ _ qInv_even, block_one] using h

theorem correction_binding :
    block correction 0=block qInv 0*numerator movingBase := by
  simp only [ActualAffineReceivingNormalization.correction,
    ActualAffineReceivingNormalization.xInv, ActualOddElimination.p,
    numerator, donorBlock, block_sub, block_smul,
    block_mul _ _ qInv_even, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]

/-- Multiplication by the original linear gauge factor removes the
inverse of Q from the actual correction, leaving an explicit quadratic. -/
theorem correction_linear_factor :
    block correction 0*linearFactor movingBase= -correctedQuotient movingBase := by
  have h := congrArg (fun T : PhysicalSource.M4 (K:=K) => block qInv 0*T)
    actual_ruling_identity
  rw [Matrix.mul_add, ← mul_assoc (block qInv 0) (quadratic movingBase),
    block_inverse, one_mul, ← mul_assoc (block qInv 0) (numerator movingBase),
    ← correction_binding, mul_zero] at h
  exact eq_neg_of_add_eq_zero_right h

end
end Brent.Paper2.Nonlinear.ActualRulingCharacteristicIdentity
