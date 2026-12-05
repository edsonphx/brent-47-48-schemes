import Brent.Paper2.Nonlinear.DonorEvenResolventSamplesZero
import Brent.Paper2.Nonlinear.DonorEvenResolventSamplesOne
import Brent.Paper2.Nonlinear.DonorEvenResolventSamplesNegOne
import Brent.Paper2.Nonlinear.DonorEvenResolventSamplesTwo
import Brent.Paper2.Nonlinear.DonorEvenResolventSamplesNegTwo
import Brent.Paper2.Nonlinear.DonorEvenResolventSourceDegree

/-! The reduced even donor resolvent identity on the original source.
Interpolation cancels only the fixed integer twenty-four. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
open PhysicalSource SourceAlternating EtaDivisionData DonorResolventSourcePolynomial
open DonorResolventSourceDegree DonorDivisionResidueQuotient QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem residue_zero (p : Base K) : residue p=0 := by
  apply residue_zero_of_grid
  intro i j
  fin_cases i
  · fin_cases j
    · exact sample_zero_zero p
    · exact sample_zero_one p
    · exact sample_zero_neg_one p
    · exact sample_zero_two p
    · exact sample_zero_neg_two p
  · fin_cases j
    · exact sample_one_zero p
    · exact sample_one_one p
    · exact sample_one_neg_one p
    · exact sample_one_two p
    · exact sample_one_neg_two p
  · fin_cases j
    · exact sample_neg_one_zero p
    · exact sample_neg_one_one p
    · exact sample_neg_one_neg_one p
    · exact sample_neg_one_two p
    · exact sample_neg_one_neg_two p
  · fin_cases j
    · exact sample_two_zero p
    · exact sample_two_one p
    · exact sample_two_neg_one p
    · exact sample_two_two p
    · exact sample_two_neg_two p
  · fin_cases j
    · exact sample_neg_two_zero p
    · exact sample_neg_two_one p
    · exact sample_neg_two_neg_one p
    · exact sample_neg_two_two p
    · exact sample_neg_two_neg_two p

theorem even_identity (p : Base K) :
    (p.A*p.w*cgDen p) • (quotient p 0*DonorPolynomial.P p 0)-
    (p.A*p.w*cgNum p) • (quotient p 0*DonorPolynomial.P p 1)-
    (p.A*(p.w+p.z)*cgDen p) • (quotient p 1*DonorPolynomial.P p 1)=
      reducedScale p • (etaDen p • DonorPolynomial.P p 1) :=
  sub_eq_zero.mp (residue_zero p)

end Brent.Paper2.Nonlinear.Receiving.DonorEvenResolvent
