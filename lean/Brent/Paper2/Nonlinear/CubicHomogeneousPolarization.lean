import Brent.Paper2.Nonlinear.ActualCubic
import Brent.Paper2.Nonlinear.FiniteBoundaryCrossReduction

/-! Exact homogeneous cubic extraction by the odd part of the
determinant. The chart constant is factored out before any
source-specific cancellation, with no modular interpolation. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicHomogeneousPolarization
open PhysicalSource CubicBalance ActualCubic ActualNumerators
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def homogeneous (A B : M4 (K:=K)) : K :=
  (coeff A B 0).ccc

set_option maxHeartbeats 0 in
theorem homogeneous_expand (A B C : M4 (K:=K)) (c d : K) :
    homogeneous A (c • B+d • C)=top (coeff A B C) c d := by
  simp [homogeneous,coeff,rowDet,top,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxHeartbeats 0 in
theorem homogeneous_constant_scale (A B : M4 (K:=K)) (t : K) :
    homogeneous (t • A) B=t*homogeneous A B := by
  simp [homogeneous,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- The cubic part is the difference of two polarized determinants
with exactly one physical R1 row. This removes the chart constant
and its root-separation factor from all four cubic coefficients. -/
theorem actual_top (b : GraphBase K) (l m c d : K) :
    top (chartCoeff b l m) c d=(m-l)*
      (homogeneous (block (R b.physical 1) 0)
        (block (c • (-PhysicalReference.refU b l)+d • PhysicalReference.refU b m) 0)-
       homogeneous (block (R b.physical 1) 1)
        (block (c • (-PhysicalReference.refU b l)+d • PhysicalReference.refU b m) 1)) := by
  have h (a b : CubicReduction.Coeff K) :
      top (difference a b) c d=top a c d-top b c d := by
    simp [top,difference] <;> ring
  rw [chartCoeff,h,← homogeneous_expand,← homogeneous_expand,
    chartConstant_eq,block_smul,block_smul,
    homogeneous_constant_scale,homogeneous_constant_scale]
  simp only [block_add,block_smul]
  ring

/-- The mixed ratio reduces to one polarized determinant identity
on the actual homogeneous boundary direction. The pure coefficients
are deliberately retained as explicit prerequisites. -/
theorem actual_mixed_of_polarization (s : Source K) (l m : K)
    (ha : mixLeft s l m 0≠0) (hb : mixRight s l m 0≠0)
    (hc : (chartCoeff s.base l m).ccc=0)
    (hd : (chartCoeff s.base l m).ddd=0)
    (hpol : let T := mixRight s l m 0 • (-PhysicalReference.refU s.base l)+
        (-mixLeft s l m 0) • PhysicalReference.refU s.base m
      homogeneous (block (R s.base.physical 1) 0) (block T 0)=
      homogeneous (block (R s.base.physical 1) 1) (block T 1)) :
    (chartCoeff s.base l m).ccd*mixRight s l m 0=
      (chartCoeff s.base l m).cdd*mixLeft s l m 0 := by
  apply FiniteBoundaryCrossReduction.mixed_ratio _ _ _ ha hb hc hd
  rw [actual_top,hpol,sub_self,mul_zero]

end Brent.Paper2.Nonlinear.Receiving.CubicHomogeneousPolarization
