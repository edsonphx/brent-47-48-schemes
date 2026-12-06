import Brent.Paper2.Nonlinear.AdjugatePencilCoefficients
import Brent.Paper2.Nonlinear.PencilCoefficientData
import Mathlib.Tactic.NormNum

/-! A common source factor in the original receiving adjugate pencil.
The matrices below are exactly the defining expressions of
SourceAlternating.p0 and SourceAlternating.p1. All six physical variables
are retained, and the factor is multiplied rather than cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingAdjugateDivisibility

open PhysicalSource SourceEvenDet SpectralCofactorSource
variable {K : Type*} [Field K] [CharZero K]

/-- The first receiving coefficient in position (0,2), with its original
source factor retained. -/
theorem coefficient_zero_zero_two (b : Base K) :
    adjCoeff (b.A • recvP b 1) (-recvP b 0) 0 0 2 =
      ((b.s+b.r)*(b.s*b.r+1))*
        (-2*b.A^4*b.z*(b.w+b.z)*b.r*(b.r+1)*b.s*
          (b.A*b.T*b.r*b.s+b.A*b.T+b.A*b.r+b.A*b.s+
            b.T^2*b.r+b.T^2*b.s+b.T*b.r*b.s+b.T)*
          f b*(b.z+2)*b.w*(b.A-b.T)) := by
  simp only [adjCoeff,minorCoeff,Matrix.submatrix_apply,
    Matrix.smul_apply,smul_eq_mul,Matrix.neg_apply,recvP,recvWeight,
    recvGraph,DonorPolynomial.smallH,DonorPolynomial.smallH1,
    SmallDet.det3,Fin.succAbove,Fin.castSucc,Fin.castAdd,Fin.castLE,Fin.succ,
    Fin.lt_def,Fin.ext_iff]
  norm_num
  ring

end Brent.Paper2.Nonlinear.Receiving.ReceivingAdjugateDivisibility
