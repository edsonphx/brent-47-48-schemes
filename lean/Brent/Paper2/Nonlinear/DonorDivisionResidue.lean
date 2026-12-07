import Brent.Paper2.Nonlinear.DonorDivisionSamplesZero
import Brent.Paper2.Nonlinear.DonorDivisionSamplesOne
import Brent.Paper2.Nonlinear.DonorDivisionSamplesNegativeOne
import Brent.Paper2.Nonlinear.DonorDivisionSamplesTwo
import Brent.Paper2.Nonlinear.DonorDivisionSamplesNegativeTwo
import Brent.Paper2.Nonlinear.DonorDivisionSourceDegree

/-! The original donor residue vanishes without excluding any source
or graph coordinate. Separate quartic degree bounds justify the exact
source grid; no finite sampling of physical graph coordinates is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionResidue
open PhysicalSource DonorDivisionPolynomial DonorResolventSourceDegree
open DonorDivisionResidueQuotient DonorDivisionSourceDegree DonorDivisionSourceSamples
open QuarticMatrixSampling
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem source_grid (p : Base K) (h : Fin 2) (i j : Fin 5) :
    residueQuotient (sourceAt p (nodes i) (nodes j)) h=0 := by
  fin_cases i <;> fin_cases j
  · exact sample_zero_zero p h
  · exact sample_zero_one p h
  · exact sample_zero_neg_one p h
  · exact sample_zero_two p h
  · exact sample_zero_neg_two p h
  · exact sample_one_zero p h
  · exact sample_one_one p h
  · exact sample_one_neg_one p h
  · exact sample_one_two p h
  · exact sample_one_neg_two p h
  · exact sample_neg_one_zero p h
  · exact sample_neg_one_one p h
  · exact sample_neg_one_neg_one p h
  · exact sample_neg_one_two p h
  · exact sample_neg_one_neg_two p h
  · exact sample_two_zero p h
  · exact sample_two_one p h
  · exact sample_two_neg_one p h
  · exact sample_two_two p h
  · exact sample_two_neg_two p h
  · exact sample_neg_two_zero p h
  · exact sample_neg_two_one p h
  · exact sample_neg_two_neg_one p h
  · exact sample_neg_two_two p h
  · exact sample_neg_two_neg_two p h

theorem quotient_zero (p : Base K) (h : Fin 2) : residueQuotient p h=0 :=
  quotient_zero_of_grid p h (source_grid p h)

theorem residue_vanishes (p : Base K) (h : Fin 2) : residue p h=0 :=
  residue_zero_of_quotient p h (quotient_zero p h)

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionResidue
