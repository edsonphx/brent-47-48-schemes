import Brent.Paper2.Nonlinear.DonorDeterminantSourceBridge
import Brent.Paper2.Nonlinear.DonorEvenPencilDeterminant

/-! Four absent source positions. First compare the source coefficient
with the existing homogeneous parity forms at arbitrary weights. Only
after that small polynomial calculation specialize the graph coordinates;
the already proved linear and constant identities eliminate both forms. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantSourceParity
open PhysicalSource DonorDeterminantSourceBridge
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem square_linear_zero_factor (p : Base K) (t : K) (w d : Fin 4 → K) :
    DonorDeterminantQuotientData.sourceCoefficients p.A p.T t w d 3 =
      2*ShiftedEvenPencilDeterminant.constantCoefficient p 1 t w d -
        4*((p.A-t^2)*(p.A-p.T)+t*(2*p.A*(p.T+1)))*DonorReferenceDeterminant.linearCoefficient p w d := by
  simp [DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,
    ShiftedEvenPencilDeterminant.constantCoefficient,
    DonorReferenceDeterminant.linearCoefficient,
    DonorReferenceDeterminant.firstCombination,DonorReferenceDeterminant.secondCombination,
    EvenPencilMinors.firstDirection,EvenPencilMinors.secondDirection,k] <;> ring

theorem square_linear_zero (p : Base K) (t : K) :
    graphCoefficients p t 3 = 0 := by
  unfold graphCoefficients
  rw [square_linear_zero_factor, DonorEvenPencilDeterminant.constant_coefficient_zero,
    DonorEvenPencilDeterminant.linear_coefficient_zero]
  ring

private theorem linear_square_zero_factor (p : Base K) (t : K) (w d : Fin 4 → K) :
    DonorDeterminantQuotientData.sourceCoefficients p.A p.T t w d 4 =
      2*ShiftedEvenPencilDeterminant.constantCoefficient p 1 t w d -
        4*((p.A-t^2)*p.A*(p.T+1)+t*(-p.A^2+p.A*p.T^2+2*p.A*p.T+p.A+p.T^2))*DonorReferenceDeterminant.linearCoefficient p w d := by
  simp [DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,
    ShiftedEvenPencilDeterminant.constantCoefficient,
    DonorReferenceDeterminant.linearCoefficient,
    DonorReferenceDeterminant.firstCombination,DonorReferenceDeterminant.secondCombination,
    EvenPencilMinors.firstDirection,EvenPencilMinors.secondDirection,k] <;> ring

theorem linear_square_zero (p : Base K) (t : K) :
    graphCoefficients p t 4 = 0 := by
  unfold graphCoefficients
  rw [linear_square_zero_factor, DonorEvenPencilDeterminant.constant_coefficient_zero,
    DonorEvenPencilDeterminant.linear_coefficient_zero]
  ring

private theorem cube_square_zero_factor (p : Base K) (t : K) (w d : Fin 4 → K) :
    DonorDeterminantQuotientData.sourceCoefficients p.A p.T t w d 8 =
      2*ShiftedEvenPencilDeterminant.constantCoefficient p 1 t w d -
        4*((p.A-t^2)*(p.A*p.T-p.T^2)+t*(2*p.A*p.T*(p.T+1)))*DonorReferenceDeterminant.linearCoefficient p w d := by
  simp [DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,
    ShiftedEvenPencilDeterminant.constantCoefficient,
    DonorReferenceDeterminant.linearCoefficient,
    DonorReferenceDeterminant.firstCombination,DonorReferenceDeterminant.secondCombination,
    EvenPencilMinors.firstDirection,EvenPencilMinors.secondDirection,k] <;> ring

theorem cube_square_zero (p : Base K) (t : K) :
    graphCoefficients p t 8 = 0 := by
  unfold graphCoefficients
  rw [cube_square_zero_factor, DonorEvenPencilDeterminant.constant_coefficient_zero,
    DonorEvenPencilDeterminant.linear_coefficient_zero]
  ring

private theorem square_cube_zero_factor (p : Base K) (t : K) (w d : Fin 4 → K) :
    DonorDeterminantQuotientData.sourceCoefficients p.A p.T t w d 9 =
      2*ShiftedEvenPencilDeterminant.constantCoefficient p 1 t w d -
        4*((p.A-t^2)*(-p.T^2-p.T)+t*(p.A^2+p.A*p.T^2+2*p.A*p.T+p.A-p.T^2))*DonorReferenceDeterminant.linearCoefficient p w d := by
  simp [DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,
    ShiftedEvenPencilDeterminant.constantCoefficient,
    DonorReferenceDeterminant.linearCoefficient,
    DonorReferenceDeterminant.firstCombination,DonorReferenceDeterminant.secondCombination,
    EvenPencilMinors.firstDirection,EvenPencilMinors.secondDirection,k] <;> ring

theorem square_cube_zero (p : Base K) (t : K) :
    graphCoefficients p t 9 = 0 := by
  unfold graphCoefficients
  rw [square_cube_zero_factor, DonorEvenPencilDeterminant.constant_coefficient_zero,
    DonorEvenPencilDeterminant.linear_coefficient_zero]
  ring

end Brent.Paper2.Nonlinear.DonorDeterminantSourceParity
