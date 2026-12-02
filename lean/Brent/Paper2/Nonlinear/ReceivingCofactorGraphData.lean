import Brent.Paper2.Nonlinear.ReceivingCofactorSourcePolynomial
import Brent.Paper2.Nonlinear.RulingGraphDirection
import Brent.Paper2.Nonlinear.RulingSourceSquareData
import Brent.Paper2.Nonlinear.SourceParityInterpolation

/-! Original graph scalars for the compact cofactor certificates. The
source evaluations are used only with the proved nine-position
interpolation; every graph coordinate remains symbolic. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorGraphData
open PhysicalSource SpectralCofactorSource
open ReceivingCofactorFrame ReceivingCofactorSourcePolynomial
open RulingDeterminant
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def amplitude (b : Base K) : K :=
  (4*b.A*b.T*G b*b.w*(b.w+b.z))*(16*b.A^4*b.T*(b.A+1)*k b)

def numeratorFactor (b : Base K) : K :=
  amplitude b*b.s*b.r^4*ReceivingAdjugateFrame.divisor b*sourceSquareRoot b

def sample (b : Base K) (i : Fin 9) : Base K :=
  sourceBase b (SourceParityInterpolation.sampleS i : K)
    (SourceParityInterpolation.sampleR i : K)

theorem numerator03_trace (b : Base K) :
    numeratorCoefficient b 0 3=
      Matrix.trace (adj4 (leftConstant b*(rightLinear b).transpose)) := by
  rw [numeratorCoefficient,AdjugateCoefficientTrace.coefficient_zero,
    AdjugateCoefficientTrace.coefficient_three]
  exact AdjugateCoefficientTrace.adjugate_product _ _

theorem numerator13_trace (b : Base K) :
    numeratorCoefficient b 1 3=
      Matrix.trace (adjCoeff
        (leftConstant b*(rightLinear b).transpose)
        (leftLinear b*(rightLinear b).transpose) 1) := by
  rw [numeratorCoefficient,AdjugateCoefficientTrace.coefficient_three]
  exact AdjugateCoefficientTrace.fixed_right _ _ _ 1

theorem numerator02_trace (b : Base K) :
    numeratorCoefficient b 0 2=
      Matrix.trace (adjCoeff
        (leftConstant b*(rightConstant b).transpose)
        (leftConstant b*(rightLinear b).transpose) 2) := by
  rw [numeratorCoefficient,AdjugateCoefficientTrace.coefficient_zero]
  exact AdjugateCoefficientTrace.fixed_left _ _ _ 2

theorem amplitude_sourceBase (b : Base K) (s r : K) :
    amplitude (sourceBase b s r)=amplitude b := rfl

theorem ratioNum_sourceBase (b : Base K) (s r : K) :
    ratioNum (sourceBase b s r)=ratioNum b := rfl

theorem ratioDen_sourceBase (b : Base K) (s r : K) :
    ratioDen (sourceBase b s r)=ratioDen b := rfl

theorem cgNum_sourceBase (b : Base K) (s r : K) :
    SourceAlternating.cgNum (sourceBase b s r)=SourceAlternating.cgNum b := rfl

theorem cgDen_sourceBase (b : Base K) (s r : K) :
    SourceAlternating.cgDen (sourceBase b s r)=SourceAlternating.cgDen b := rfl

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorGraphData
