import Brent.Paper2.Nonlinear.SpectralCofactorFrameBinding
import Brent.Paper2.Nonlinear.ReceivingCofactorProportionality
import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two original raw cofactor relations on the existing physical
source open. Only the explicit graph weight and the already excluded
coordinate z are cancelled; the source divisor is never cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactor
open PhysicalSource SourceAlternating RulingDeterminant SpectralGauge
open ReceivingCofactorFrame ReceivingCofactorProportionality
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem frame_weight_ne_zero (b : Base K) (u : UnitOpen b) (hr : b.r≠0) :
    ReceivingCofactorFrame.weight b≠0 := by
  rw [weight_formula]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (show (4 : K)≠0 by norm_num) (pow_ne_zero 2 hr)) u.A) u.T) u.G) u.w) u.wz

theorem cleared_c_of_units (b : Base K) (u : UnitOpen b) (hr : b.r≠0) :
    ratioDen b*rawCoeff b 1 3=ratioNum b*rawCoeff b 0 3 := by
  have h03 := rawCoeff_frame_factor b 0 3
  have h13 := rawCoeff_frame_factor b 1 3
  have n03 := numerator03_factor b
  have n13 := numerator13_factor b
  apply mul_left_cancel₀ (mul_ne_zero u.z (frame_weight_ne_zero b u hr))
  linear_combination
    b.z*ratioDen b*h13-b.z*ratioNum b*h03+
    (ReceivingAdjugateFrame.divisor b)^4*ratioDen b*n13-
    (ReceivingAdjugateFrame.divisor b)^4*ratioNum b*n03

theorem cleared_a_of_units (b : Base K) (u : UnitOpen b) (hr : b.r≠0) :
    cgDen b*ratioDen b*rawCoeff b 0 2=
      (cgNum b*ratioDen b+b.A*cgDen b*ratioNum b)*rawCoeff b 0 3 := by
  have h03 := rawCoeff_frame_factor b 0 3
  have h02 := rawCoeff_frame_factor b 0 2
  have n03 := numerator03_factor b
  have n02 := numerator02_factor b
  apply mul_left_cancel₀ (mul_ne_zero u.z (frame_weight_ne_zero b u hr))
  linear_combination
    b.z*cgDen b*ratioDen b*h02-
    b.z*(cgNum b*ratioDen b+b.A*cgDen b*ratioNum b)*h03+
    (ReceivingAdjugateFrame.divisor b)^4*ratioDen b*n02-
    (ReceivingAdjugateFrame.divisor b)^4*
      (cgNum b*ratioDen b+b.A*cgDen b*ratioNum b)*n03

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactor
