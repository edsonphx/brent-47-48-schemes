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

theorem cert_0_0 (p : Base K) : coefficient p 0 0=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 0 0

theorem cert_0_1 (p : Base K) : coefficient p 0 1=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 0 1

theorem cert_0_2 (p : Base K) : coefficient p 0 2=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 0 2

theorem cert_0_3 (p : Base K) : coefficient p 0 3=0 := by
  exact FirstJetDiagonalRemainder.coefficient_zero p 0 3

theorem coefficient_0 (p : Base K) (j : Fin 4) : coefficient p 0 j=0 := by
  fin_cases j
  · exact cert_0_0 p
  · exact cert_0_1 p
  · exact cert_0_2 p
  · exact cert_0_3 p

theorem total_0 (p : Base K) : total p 0=0 := by
  rw [total_coefficient]
  simp only [coefficient_0,mul_zero,Finset.sum_const_zero]

end Brent.Paper2.Nonlinear.Receiving.FirstJetCoefficient
