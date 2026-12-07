import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSamplesZero
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSamplesOne
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSamplesNegOne
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSamplesTwo
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderSamplesNegTwo
import Brent.Paper2.Nonlinear.FirstJetCrossRemainderDegree

/-! Vanishing of the compact cross remainder over the complete source.
No source coordinate or graph coefficient is inverted. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
open PhysicalSource DonorResolventSourceDegree QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem remainder_zero (p : Base K) (h : Fin 2) (i j : Fin 4) :
    remainder p h i j=0 := by
  apply remainder_zero_of_grid
  intro a b
  fin_cases a
  · fin_cases b
    · exact sample_zero_zero p h i j
    · exact sample_zero_one p h i j
    · exact sample_zero_neg_one p h i j
    · exact sample_zero_two p h i j
    · exact sample_zero_neg_two p h i j
  · fin_cases b
    · exact sample_one_zero p h i j
    · exact sample_one_one p h i j
    · exact sample_one_neg_one p h i j
    · exact sample_one_two p h i j
    · exact sample_one_neg_two p h i j
  · fin_cases b
    · exact sample_neg_one_zero p h i j
    · exact sample_neg_one_one p h i j
    · exact sample_neg_one_neg_one p h i j
    · exact sample_neg_one_two p h i j
    · exact sample_neg_one_neg_two p h i j
  · fin_cases b
    · exact sample_two_zero p h i j
    · exact sample_two_one p h i j
    · exact sample_two_neg_one p h i j
    · exact sample_two_two p h i j
    · exact sample_two_neg_two p h i j
  · fin_cases b
    · exact sample_neg_two_zero p h i j
    · exact sample_neg_two_one p h i j
    · exact sample_neg_two_neg_one p h i j
    · exact sample_neg_two_two p h i j
    · exact sample_neg_two_neg_two p h i j

end Brent.Paper2.Nonlinear.Receiving.FirstJetCrossRemainder
