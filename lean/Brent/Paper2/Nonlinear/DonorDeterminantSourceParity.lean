import Brent.Paper2.Nonlinear.DonorDeterminantSourceBridge

/-! Four absent source positions of the original donor determinant quotient. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantSourceParity
open PhysicalSource DonorDeterminantSourceBridge
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem square_linear_zero (p : Base K) (t : K) :
    graphCoefficients p t 3 = 0 := by
  simp [graphCoefficients,DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,DonorEvenPencilDeterminant.weights,
    DonorReferenceDeterminant.referenceWeights,DonorEvenPencilDeterminant.diagonal,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_square_zero (p : Base K) (t : K) :
    graphCoefficients p t 4 = 0 := by
  simp [graphCoefficients,DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,DonorEvenPencilDeterminant.weights,
    DonorReferenceDeterminant.referenceWeights,DonorEvenPencilDeterminant.diagonal,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem cube_square_zero (p : Base K) (t : K) :
    graphCoefficients p t 8 = 0 := by
  simp [graphCoefficients,DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,DonorEvenPencilDeterminant.weights,
    DonorReferenceDeterminant.referenceWeights,DonorEvenPencilDeterminant.diagonal,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem square_cube_zero (p : Base K) (t : K) :
    graphCoefficients p t 9 = 0 := by
  simp [graphCoefficients,DonorDeterminantQuotientData.sourceCoefficients,
    DonorDeterminantQuotientData.contraction,DonorDeterminantQuotientData.weights,
    DonorDeterminantSourceData.coefficients,DonorEvenPencilDeterminant.weights,
    DonorReferenceDeterminant.referenceWeights,DonorEvenPencilDeterminant.diagonal,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

end Brent.Paper2.Nonlinear.DonorDeterminantSourceParity
