import Brent.Paper2.Nonlinear.DonorDeterminantRemainderData
import Brent.Paper2.Nonlinear.DonorDeterminantSourceParity

/-! The nine nonzero source positions of the original cleared donor remainder.
Each identity keeps all graph parameters independent. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantRemainderRows
open PhysicalSource SourceAlternating Receiving.RulingDeterminant
open DonorDeterminantSourceBridge DonorDeterminantRemainderData
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option maxRecDepth 100000

theorem constant_s_squared (p : Base K) :
    constantRow p 0 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 0 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_squared (p : Base K) :
    linearRow p 0 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 0 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_r (p : Base K) :
    constantRow p 1 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 1 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_r (p : Base K) :
    linearRow p 1 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 1 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_r_squared (p : Base K) :
    constantRow p 2 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 2 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_r_squared (p : Base K) :
    linearRow p 2 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 2 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_cubed_r (p : Base K) :
    constantRow p 5 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 5 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_cubed_r (p : Base K) :
    linearRow p 5 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 5 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_squared_r_squared (p : Base K) :
    constantRow p 6 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 6 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_squared_r_squared (p : Base K) :
    linearRow p 6 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 6 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_r_cubed (p : Base K) :
    constantRow p 7 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 7 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_r_cubed (p : Base K) :
    linearRow p 7 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 7 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_fourth_r_squared (p : Base K) :
    constantRow p 10 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 10 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_fourth_r_squared (p : Base K) :
    linearRow p 10 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 10 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_cubed_r_cubed (p : Base K) :
    constantRow p 11 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 11 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_cubed_r_cubed (p : Base K) :
    linearRow p 11 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 11 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_s_squared_r_fourth (p : Base K) :
    constantRow p 12 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p 12 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem linear_s_squared_r_fourth (p : Base K) :
    linearRow p 12 =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p 12 := by
  simp [constantRow,linearRow,QuarticQuadraticRemainder.constantCoordinate,
    QuarticQuadraticRemainder.linearCoordinate,clearedGraphCoefficients,
    QuarticCoefficientSampling.clearedCoefficients,graphCoefficients,
    DonorDeterminantQuotientData.sourceCoefficients,DonorDeterminantQuotientData.contraction,
    DonorDeterminantQuotientData.weights,DonorDeterminantSourceData.coefficients,
    DonorEvenPencilDeterminant.weights,DonorReferenceDeterminant.referenceWeights,
    DonorEvenPencilDeterminant.diagonal,squareCoefficients,prototype0,prototype1,
    graphSquare,j5,j6,j12,j13,wSquare,pp,qq,pqPlus,pqMinus,cgNum,cgDen,
    G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem constant_factor (p : Base K) (j : Fin 13) :
    constantRow p j =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype0 p*squareCoefficients p j := by
  fin_cases j
  · exact constant_s_squared p
  · exact constant_s_r p
  · exact constant_r_squared p
  · simp [constantRow,QuarticQuadraticRemainder.constantCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.square_linear_zero,squareCoefficients]
  · simp [constantRow,QuarticQuadraticRemainder.constantCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.linear_square_zero,squareCoefficients]
  · exact constant_s_cubed_r p
  · exact constant_s_squared_r_squared p
  · exact constant_s_r_cubed p
  · simp [constantRow,QuarticQuadraticRemainder.constantCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.cube_square_zero,squareCoefficients]
  · simp [constantRow,QuarticQuadraticRemainder.constantCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.square_cube_zero,squareCoefficients]
  · exact constant_s_fourth_r_squared p
  · exact constant_s_cubed_r_cubed p
  · exact constant_s_squared_r_fourth p

theorem linear_factor (p : Base K) (j : Fin 13) :
    linearRow p j =
      24*p.z*(p.w+p.z)^2*(p.z+2)*prototype1 p*squareCoefficients p j := by
  fin_cases j
  · exact linear_s_squared p
  · exact linear_s_r p
  · exact linear_r_squared p
  · simp [linearRow,QuarticQuadraticRemainder.linearCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.square_linear_zero,squareCoefficients]
  · simp [linearRow,QuarticQuadraticRemainder.linearCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.linear_square_zero,squareCoefficients]
  · exact linear_s_cubed_r p
  · exact linear_s_squared_r_squared p
  · exact linear_s_r_cubed p
  · simp [linearRow,QuarticQuadraticRemainder.linearCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.cube_square_zero,squareCoefficients]
  · simp [linearRow,QuarticQuadraticRemainder.linearCoordinate,
      clearedGraphCoefficients,QuarticCoefficientSampling.clearedCoefficients,
      DonorDeterminantSourceParity.square_cube_zero,squareCoefficients]
  · exact linear_s_fourth_r_squared p
  · exact linear_s_cubed_r_cubed p
  · exact linear_s_squared_r_fourth p

end Brent.Paper2.Nonlinear.DonorDeterminantRemainderRows
