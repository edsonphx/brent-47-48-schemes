import Brent.Paper2.Nonlinear.CrossSecondLowerMinorBinding
import Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitnessCertificate

/-! An exact left-inverse certificate for the original selected cross minor.
The original Gaussian inverse generator has a separate proof obligation. -/

namespace Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
open CrossRuling
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem witness_original_product : leftInverseWitness * minor 1 1 = (1 : M 160) := by
  rw [minor_eq_table, witness_product]

theorem original_minor_nonzero : (minor 1 1).det ≠ 0 := by
  intro h
  have hd := congrArg Matrix.det witness_original_product
  rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at hd
  exact (by decide +kernel : (0 : F) ≠ 1) hd

end Brent.Paper2.Nonlinear.CrossSecondLowerPackedWitness
