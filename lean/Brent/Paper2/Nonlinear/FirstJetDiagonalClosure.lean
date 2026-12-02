import Brent.Paper2.Nonlinear.FirstJetDiagonalBinding
import Brent.Paper2.Nonlinear.FirstJetDiagonalSampleOneOne
import Brent.Paper2.Nonlinear.FirstJetDiagonalSampleOneNegOne
import Brent.Paper2.Nonlinear.FirstJetDiagonalSampleTwoOne
import Brent.Paper2.Nonlinear.FirstJetDiagonalSampleOneTwo

/-! The original diagonal coefficients from bounded graph certificates.
The graph boundary z+1=0 is proved separately before any cancellation. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetDiagonalRemainder
open PhysicalSource DonorResolventSourceDegree FirstJetCoefficient
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem coefficient_zero (p : Base K) (i j : Fin 4) :
    coefficient p i j=0 := by
  by_cases hz : p.z+1=0
  · exact coefficient_zero_of_z_add_one_eq_zero p i j hz
  · apply coefficient_zero_of_samples p i j
    · exact total_zero_of_remainder (sourceAt p 1 1) i
        (by norm_num [sourceAt]) (by norm_num [sourceAt])
        (by simpa only [sourceAt] using hz) (sample_one_one p i)
    · exact total_zero_of_remainder (sourceAt p 1 (-1)) i
        (by norm_num [sourceAt]) (by norm_num [sourceAt])
        (by simpa only [sourceAt] using hz) (sample_one_neg_one p i)
    · exact total_zero_of_remainder (sourceAt p 2 1) i
        (by norm_num [sourceAt]) (by norm_num [sourceAt])
        (by simpa only [sourceAt] using hz) (sample_two_one p i)
    · exact total_zero_of_remainder (sourceAt p 1 2) i
        (by norm_num [sourceAt]) (by norm_num [sourceAt])
        (by simpa only [sourceAt] using hz) (sample_one_two p i)

theorem total_zero (p : Base K) (i : Fin 4) : total p i=0 := by
  rw [total_coefficient]
  simp only [coefficient_zero,mul_zero,Finset.sum_const_zero]

end Brent.Paper2.Nonlinear.Receiving.FirstJetDiagonalRemainder
