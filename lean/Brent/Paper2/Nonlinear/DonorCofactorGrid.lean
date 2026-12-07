import Brent.Paper2.Nonlinear.DonorCofactorGridAtZero
import Brent.Paper2.Nonlinear.DonorCofactorGridAtOne
import Brent.Paper2.Nonlinear.DonorCofactorGridAtNegativeOne
import Brent.Paper2.Nonlinear.DonorCofactorGridAtTwo
import Brent.Paper2.Nonlinear.DonorCofactorGridAtNegativeTwo
import Brent.Paper2.Nonlinear.DonorCofactorGridAtThree

/-! The thirty-six source samples determine the original reduced donor words.
The grid is used only in s,r; A,T,z,w retain their original arbitrary values. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorGrid
open PhysicalSource DonorCofactorSourceDegree DonorCofactorFrame
variable {K : Type*} [Field K] [CharZero K]

theorem word02_grid (b : Base K) (i j : Fin 6) :
    defect b 0 2
      (QuinticCoefficientSampling.nodes i) (QuinticCoefficientSampling.nodes j)=0 := by
  fin_cases i <;> fin_cases j
  · simpa [QuinticCoefficientSampling.nodes] using word02_zero_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word02_zero_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_zero_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_zero_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_zero_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_zero_three b
  · simpa [QuinticCoefficientSampling.nodes] using word02_one_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word02_one_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_one_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_one_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_one_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_one_three b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_one_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_one_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_one_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_one_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_one_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_one_three b
  · simpa [QuinticCoefficientSampling.nodes] using word02_two_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word02_two_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_two_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_two_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_two_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_two_three b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_two_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_two_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_two_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_two_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_two_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_negative_two_three b
  · simpa [QuinticCoefficientSampling.nodes] using word02_three_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word02_three_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_three_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word02_three_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_three_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word02_three_three b

theorem reduced_word02 (b : Base K) :
    reducedWord b 0 2=reducedWord b 2 0 :=
  reduced_word_eq_of_grid b 0 2 (word02_grid b)

theorem word03_grid (b : Base K) (i j : Fin 6) :
    defect b 0 3
      (QuinticCoefficientSampling.nodes i) (QuinticCoefficientSampling.nodes j)=0 := by
  fin_cases i <;> fin_cases j
  · simpa [QuinticCoefficientSampling.nodes] using word03_zero_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word03_zero_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_zero_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_zero_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_zero_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_zero_three b
  · simpa [QuinticCoefficientSampling.nodes] using word03_one_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word03_one_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_one_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_one_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_one_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_one_three b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_one_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_one_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_one_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_one_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_one_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_one_three b
  · simpa [QuinticCoefficientSampling.nodes] using word03_two_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word03_two_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_two_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_two_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_two_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_two_three b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_two_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_two_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_two_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_two_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_two_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_negative_two_three b
  · simpa [QuinticCoefficientSampling.nodes] using word03_three_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word03_three_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_three_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word03_three_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_three_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word03_three_three b

theorem reduced_word03 (b : Base K) :
    reducedWord b 0 3=reducedWord b 3 0 :=
  reduced_word_eq_of_grid b 0 3 (word03_grid b)

theorem word23_grid (b : Base K) (i j : Fin 6) :
    defect b 2 3
      (QuinticCoefficientSampling.nodes i) (QuinticCoefficientSampling.nodes j)=0 := by
  fin_cases i <;> fin_cases j
  · simpa [QuinticCoefficientSampling.nodes] using word23_zero_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word23_zero_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_zero_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_zero_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_zero_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_zero_three b
  · simpa [QuinticCoefficientSampling.nodes] using word23_one_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word23_one_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_one_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_one_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_one_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_one_three b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_one_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_one_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_one_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_one_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_one_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_one_three b
  · simpa [QuinticCoefficientSampling.nodes] using word23_two_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word23_two_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_two_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_two_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_two_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_two_three b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_two_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_two_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_two_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_two_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_two_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_negative_two_three b
  · simpa [QuinticCoefficientSampling.nodes] using word23_three_zero b
  · simpa [QuinticCoefficientSampling.nodes] using word23_three_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_three_negative_one b
  · simpa [QuinticCoefficientSampling.nodes] using word23_three_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_three_negative_two b
  · simpa [QuinticCoefficientSampling.nodes] using word23_three_three b

theorem reduced_word23 (b : Base K) :
    reducedWord b 2 3=reducedWord b 3 2 :=
  reduced_word_eq_of_grid b 2 3 (word23_grid b)

end Brent.Paper2.Nonlinear.DonorCofactorGrid
