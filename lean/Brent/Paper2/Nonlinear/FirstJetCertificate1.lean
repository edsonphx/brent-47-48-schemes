import Brent.Paper2.Nonlinear.FirstJetCoefficient
import Brent.Paper2.Nonlinear.FirstJetDiagonalClosure

/-! Exact graph-coefficient normalization of the original odd diagonal
first jet. All graph variables are independent. The four donor
coefficients are proved separately before the physical identity is
assembled. These are characteristic-zero symbolic polynomial checks;
they are not evaluation at four graph points. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient
open PhysicalSource SourceAlternating GraphReflection
open DonorDivisionWords DonorDivisionPolynomial
open FirstJetSlots DonorDivisionBoundary
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem cert_1_0 (p : Base K) : coefficient p 1 0=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 1 0

theorem cert_1_1 (p : Base K) : coefficient p 1 1=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 1 1

theorem cert_1_2 (p : Base K) : coefficient p 1 2=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 1 2

theorem cert_1_3 (p : Base K) : coefficient p 1 3=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 1 3

theorem coefficient_1 (p : Base K) (j : Fin 4) : coefficient p 1 j=0 := by
  fin_cases j
  · exact cert_1_0 p
  · exact cert_1_1 p
  · exact cert_1_2 p
  · exact cert_1_3 p

theorem total_1 (p : Base K) : total p 1=0 := by
  rw [total_coefficient]
  simp only [coefficient_1,mul_zero,Finset.sum_const_zero]

end Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient
