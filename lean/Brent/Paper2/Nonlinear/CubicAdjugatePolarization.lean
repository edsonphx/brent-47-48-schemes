import Brent.Paper2.Nonlinear.CubicHomogeneousSkew
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The original cubic coefficient as an adjugate derivative, with
singular skew directions retained. No matrix is inverted. -/
namespace Brent.Paper2.Nonlinear.Receiving.CubicAdjugatePolarization
open PhysicalSource ActualCubic CubicHomogeneousPolarization
open ActualPureCubic SourceAlternating
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The homogeneous cubic is the ordinary adjugate derivative, including
singular matrix directions. -/
theorem homogeneous_adjugate (A B : M4 (K:=K)) :
    homogeneous A B=Matrix.trace (B.adjugate*A) := by
  simp [homogeneous,coeff,rowDet,Matrix.trace,Matrix.mul_apply,
    Matrix.adjugate_fin_succ_eq_det_submatrix,← SmallDet.det3_eq,
    SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- Vanishing of the Pfaffian kills every adjugate entry. This follows
from the existing skew polarization formula tested against matrix units. -/
theorem adjugate_zero_of_pf_zero (Z : M4 (K:=K))
    (hz : Z.transpose= -Z) (hp : pf Z=0) : Z.adjugate=0 := by
  ext i j
  let E : M4 (K:=K) := fun r c => if r=j ∧ c=i then 1 else 0
  have h := homogeneous_skew E Z hz
  rw [hp,zero_mul,homogeneous_adjugate] at h
  fin_cases i <;> fin_cases j <;>
    simpa [E,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_succ] using h

theorem homogeneous_left_product_zero (A C Z : M4 (K:=K))
    (hz : Z.adjugate=0) : homogeneous A (C*Z)=0 := by
  rw [homogeneous_adjugate,Matrix.adjugate_mul_distrib,hz,zero_mul,zero_mul]
  simp

end Brent.Paper2.Nonlinear.Receiving.CubicAdjugatePolarization
