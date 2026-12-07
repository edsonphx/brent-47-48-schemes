import Brent.Paper2.Nonlinear.SingularPhysicalSource
import Brent.Paper2.Nonlinear.ActualNumerators

/-! The singular original source has no cubic cross terms. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingularPhysicalResolvent
open PhysicalSource SourceAlternating ActualNumerators
open PhysicalReference (refU refJ1)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- No scalar source coefficient or reference determinant is divided out
in the singular cross case: all original cubic cross terms are zero. -/
theorem cross_cubic_zero (s : Source K) (v : Input K)
    (u : UnitOpen s.base.physical) (hd : (D s.base.physical 1).det≠0)
    (hc : cgDen s.base.physical≠0) (hr : s.base.r≠0)
    (hQ : (Q s.base).det=0) (l m : K) (h : Fin 2) (i j : Fin 8) :
    (crossCoeff s v l m h i j).ccc=0 ∧
    (crossCoeff s v l m h i j).ccd=0 ∧
    (crossCoeff s v l m h i j).cdd=0 ∧
    (crossCoeff s v l m h i j).ddd=0 := by
  have hU := reference_direction_zero s.base u hd hc hr hQ m
  have hJ := inverse_direction_zero s.base u hd hc hr hQ l
  simp [crossCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
    evenAffine,inverseAffine,hU,hJ]


end Brent.Paper2.Nonlinear.Receiving.SingularPhysicalResolvent
