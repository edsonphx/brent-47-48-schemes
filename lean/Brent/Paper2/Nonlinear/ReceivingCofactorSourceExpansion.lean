import Brent.Paper2.Nonlinear.ReceivingCofactorSourcePattern
import Brent.Paper2.Nonlinear.SourceCofactorPolarization
import Brent.Paper2.Nonlinear.RulingSourceSquareData

/-! Complete source expansions of the three original compact cofactor
numerators and the original donor source square. Graph parameters remain
coefficients; the original two source coordinates remain arbitrary. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourceExpansion
open PhysicalSource ReceivingCofactorSourcePattern
open ReceivingCofactorSourcePolynomial ReceivingCofactorFrame
open SpectralCofactorSource RulingDeterminant SourceParityInterpolation
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false

def coefficients03 (b : Base K) : Fin 9 → K :=
  SourceCofactorPattern.coefficient (data01 b)

def coefficients13 (b : Base K) : Fin 9 → K :=
  SourceCofactorPolarization.firstCoefficient (data01 b) (data11 b)

def coefficients02 (b : Base K) : Fin 9 → K :=
  SourceCofactorPolarization.secondCoefficient (data00 b) (data01 b)

theorem difference03_expansion (b : Base K) :
    numeratorDifference b 0 3=value (coefficients03 b) b.s b.r := by
  exact ReceivingCofactorSourcePattern.difference03_expansion b

theorem difference13_expansion (b : Base K) :
    2*numeratorDifference b 1 3=value (coefficients13 b) b.s b.r := by
  rw [numeratorDifference,numerator13_pattern,numerator13_pattern,
    data01_flip,data11_flip]
  exact SourceCofactorPolarization.first_expansion (data01 b) (data11 b) b.s b.r

theorem difference02_expansion (b : Base K) :
    2*numeratorDifference b 0 2=value (coefficients02 b) b.s b.r := by
  rw [numeratorDifference,numerator02_pattern,numerator02_pattern,
    data00_flip,data01_flip]
  exact SourceCofactorPolarization.second_expansion (data00 b) (data01 b) b.s b.r

theorem coefficients03_sourceBase (b : Base K) (s r : K) :
    coefficients03 (sourceBase b s r)=coefficients03 b := rfl

theorem coefficients13_sourceBase (b : Base K) (s r : K) :
    coefficients13 (sourceBase b s r)=coefficients13 b := rfl

theorem coefficients02_sourceBase (b : Base K) (s r : K) :
    coefficients02 (sourceBase b s r)=coefficients02 b := rfl

def sourceSquareCoefficients (b : Base K) : Fin 9 → K :=
  let a := (b.T+1)*j6 b*pp b
  let c := (b.A-b.T)*j12 b*pqMinus b
  let d := (b.T+1)*j5 b*qq b
  let e := (b.A-b.T)*j13 b*pqPlus b
  ![d,c+d,e+d,c,a+e+c+d,e,a+c,a+e,a]

theorem sourceSquare_expansion (b : Base K) :
    value (sourceSquareCoefficients b) b.s b.r=
      b.s*b.r^4*ReceivingAdjugateFrame.divisor b*sourceSquareRoot b := by
  simp only [value,monomial,sourceSquareCoefficients,sDegree,rDegree,
    ReceivingAdjugateFrame.divisor,sourceSquareRoot,Fin.sum_univ_succ]
  ring

theorem sourceSquareCoefficients_sourceBase (b : Base K) (s r : K) :
    sourceSquareCoefficients (sourceBase b s r)=sourceSquareCoefficients b := rfl

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourceExpansion
