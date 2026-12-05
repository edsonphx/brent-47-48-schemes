import Brent.Paper2.Nonlinear.SourceAdjugateFrameDiagonal
import Brent.Paper2.Nonlinear.SourceAdjugateData

/-! Exact second-row binding for the original source adjugate coefficients. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
open PhysicalSource DonorPolynomial SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K]

private theorem quotient_coefficient_0 (b : Base K) (j : Fin 4) :
    SourceAdjugateFrame.quotient b 0 1 j = quotient b 0 1 j := by
  rw [SourceAdjugateFrame.quotient_entry]
  fin_cases j <;>
    simp [SourceAdjugateFrame.diagonalCoefficients,quotient,
      EvenPencilFrame.leftCofactor,EvenPencilFrame.rightCofactor,
      evenPencilFrame,k,Fin.sum_univ_four] <;> ring

private theorem quotient_coefficient_1 (b : Base K) (j : Fin 4) :
    SourceAdjugateFrame.quotient b 1 1 j = quotient b 1 1 j := by
  rw [SourceAdjugateFrame.quotient_entry]
  fin_cases j <;>
    simp [SourceAdjugateFrame.diagonalCoefficients,quotient,
      EvenPencilFrame.leftCofactor,EvenPencilFrame.rightCofactor,
      evenPencilFrame,k,Fin.sum_univ_four] <;> ring

private theorem quotient_coefficient_2 (b : Base K) (j : Fin 4) :
    SourceAdjugateFrame.quotient b 2 1 j = quotient b 2 1 j := by
  rw [SourceAdjugateFrame.quotient_entry]
  fin_cases j <;>
    simp [SourceAdjugateFrame.diagonalCoefficients,quotient,
      EvenPencilFrame.leftCofactor,EvenPencilFrame.rightCofactor,
      evenPencilFrame,k,Fin.sum_univ_four] <;> ring

private theorem quotient_coefficient_3 (b : Base K) (j : Fin 4) :
    SourceAdjugateFrame.quotient b 3 1 j = quotient b 3 1 j := by
  rw [SourceAdjugateFrame.quotient_entry]
  fin_cases j <;>
    simp [SourceAdjugateFrame.diagonalCoefficients,quotient,
      EvenPencilFrame.leftCofactor,EvenPencilFrame.rightCofactor,
      evenPencilFrame,k,Fin.sum_univ_four] <;> ring

theorem factor_second_row (b : Base K) (i j : Fin 4) :
    adjCoeff (b.A • smallH1 b) (-smallH0 b) i 1 j =
      ((b.s+b.r)*(b.s*b.r+1))^2*quotient b i 1 j := by
  have hq : SourceAdjugateFrame.quotient b i 1 j = quotient b i 1 j := by
    fin_cases i
    · exact quotient_coefficient_0 b j
    · exact quotient_coefficient_1 b j
    · exact quotient_coefficient_2 b j
    · exact quotient_coefficient_3 b j
  have h := congrArg (fun M : M4 (K := K) => M 1 j)
    (SourceAdjugateFrame.coefficient_factor b i)
  simpa only [Matrix.smul_apply,smul_eq_mul,hq] using h

end Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
