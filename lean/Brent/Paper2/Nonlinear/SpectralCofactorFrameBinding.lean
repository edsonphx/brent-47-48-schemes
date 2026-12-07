import Brent.Paper2.Nonlinear.SpectralCofactorRawData
import Brent.Paper2.Nonlinear.ReceivingCofactorFrame

/-! Bind the compact alternating-frame reduction to the exact original
raw cofactor definitions used by the physical spectral trace. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralGauge
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem rawForm_frame (b : Base K) (i j : Fin 4) :
    rawForm b i j=ReceivingCofactorFrame.cofactorCoefficient b i j := rfl

theorem rawCoeff_frame (b : Base K) (i j : Fin 4) :
    rawCoeff b i j=ReceivingCofactorFrame.cofactorDifference b i j := rfl

/-- The original cofactor coefficients retain the fourth source power.
The polynomial scalar weight is kept on the left, without cancellation. -/
theorem rawCoeff_frame_factor (b : Base K) (i j : Fin 4) :
    ReceivingCofactorFrame.weight b*rawCoeff b i j=
      (ReceivingAdjugateFrame.divisor b)^4*
        ReceivingCofactorFrame.numeratorDifference b i j := by
  rw [rawCoeff_frame]
  exact ReceivingCofactorFrame.difference_factor b i j

end Brent.Paper2.Nonlinear.Receiving.SpectralGauge
