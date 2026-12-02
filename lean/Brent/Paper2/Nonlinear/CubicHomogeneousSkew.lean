import Brent.Paper2.Nonlinear.CubicDeterminantCoefficients
import Brent.Paper2.Nonlinear.AlternatingScalarForms

/-! Original cubic polarization of a skew four-by-four direction. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualPureCubic
open PhysicalSource ActualCubic CubicHomogeneousPolarization SourceAlternating
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- For skew Z the linear-in-A coefficient of det(Z+tA) depends
only on the alternating part of A. This is the Pfaffian
polarization identity with the factor two already accounted for. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem homogeneous_skew (A Z : M4 (K:=K))
    (hz : Z.transpose= -Z) :
    homogeneous A Z=pf Z*mixed (A-A.transpose) Z := by
  rw [skew_of_transpose Z hz]
  simp [homogeneous,coeff,rowDet,pf,entries,mixed,SkewProduct.pf,
    SkewProduct.skew,SmallDet.det4,SmallDet.det3,Matrix.sub_apply,
    Matrix.transpose_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

end Brent.Paper2.Nonlinear.Receiving.ActualPureCubic
