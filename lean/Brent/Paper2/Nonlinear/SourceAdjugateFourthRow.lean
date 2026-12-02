import Brent.Paper2.Nonlinear.AdjugatePencilCoefficients
import Brent.Paper2.Nonlinear.SourceAdjugateData

/-! Exact fourth-row binding for the original source adjugate coefficients. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
open PhysicalSource DonorPolynomial SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K]

theorem factor_fourth_row (b : Base K) (i j : Fin 4) :
    adjCoeff (b.A • smallH1 b) (-smallH0 b) i 3 j =
      ((b.s+b.r)*(b.s*b.r+1))^2*quotient b i 3 j := by
  fin_cases i <;> fin_cases j <;>
    simp [adjCoeff,minorCoeff,row,SmallDet.det3,smallH0,smallH1,quotient,
      Matrix.submatrix_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul,
      Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

end Brent.Paper2.Nonlinear.Receiving.SourceAdjugateFactorization
