import Brent.Paper2.Nonlinear.SourceAdjugateFirstRow
import Brent.Paper2.Nonlinear.SourceAdjugateSecondRow
import Brent.Paper2.Nonlinear.SourceAdjugateThirdRow
import Brent.Paper2.Nonlinear.SourceAdjugateFourthRow

/-! The complete source adjugate factorization retains the square of
the original source divisor and remains valid on its zero locus. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
open PhysicalSource DonorPolynomial SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K]

theorem coefficient_factor (b : Base K) (i : Fin 4) :
    adjCoeff (b.A • smallH1 b) (-smallH0 b) i =
      ((b.s+b.r)*(b.s*b.r+1))^2 • quotient b i := by
  ext j k
  fin_cases j
  · exact factor_first_row b i k
  · exact factor_second_row b i k
  · exact factor_third_row b i k
  · exact factor_fourth_row b i k

end Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
