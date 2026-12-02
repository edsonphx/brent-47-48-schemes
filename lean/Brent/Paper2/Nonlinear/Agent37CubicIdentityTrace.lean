import Brent.Paper2.Nonlinear.Agent37CubicIdentityUnits

/-! Exact determinant coefficient extraction, including right
multiplication and the mixed trace formula. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent37CubicIdentity
open PhysicalSource ActualCubic Worker16 ActualMixedCubic
open ActualPureCubic FixedRulingPolarization
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_c_homogeneous (A B C : M4 (K:=K)) :
    (coeff A B C).c=homogeneous B A := by
  simp [coeff,homogeneous,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem coeff_c_right_mul (A B C H : M4 (K:=K)) :
    (coeff (A*H) (B*H) (C*H)).c=H.det*(coeff A B C).c := by
  rw [coeff_c_homogeneous,coeff_c_homogeneous,homogeneous_right_mul]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_cdd_extract (A B C : M4 (K:=K)) :
    2*(coeff A B C).cdd=
      homogeneous A (B+C)+homogeneous A (B-C)-2*homogeneous A B := by
  simp [homogeneous,coeff,rowDet,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.sub_apply,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem coeff_cdd_right_mul (A B C H : M4 (K:=K)) :
    (coeff (A*H) (B*H) (C*H)).cdd=H.det*(coeff A B C).cdd := by
  apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num)
  rw [coeff_cdd_extract]
  simp only [← Matrix.add_mul,← Matrix.sub_mul,homogeneous_right_mul]
  rw [show (2 : K)*(H.det*(coeff A B C).cdd)=
    H.det*(2*(coeff A B C).cdd) by ring,coeff_cdd_extract]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_c_scalar_one (t : K) (B C : M4 (K:=K)) :
    (coeff (t • (1 : M4 (K:=K))) B C).c=t^3*Matrix.trace B := by
  simp [coeff,rowDet,SmallDet.det4,SmallDet.det3,Matrix.trace,
    Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coeff_cdd_one (A B : M4 (K:=K)) :
    (coeff A B 1).cdd=Matrix.trace A*Matrix.trace B-Matrix.trace (A*B) := by
  simp [coeff,rowDet,SmallDet.det4,SmallDet.det3,Matrix.trace,Matrix.mul_apply,
    Matrix.one_apply,Matrix.submatrix_apply,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem coeff_cdd_invertible (A B C : M4 (K:=K)) (hC : C.det ≠ 0) :
    (coeff A B C).cdd=C.det*
      (Matrix.trace (A*inv C)*Matrix.trace (B*inv C)-
        Matrix.trace (A*inv C*(B*inv C))) := by
  have h := coeff_cdd_right_mul (A*inv C) (B*inv C) (1 : M4 (K:=K)) C
  simp only [mul_assoc,inv_left _ hC,mul_one,one_mul,coeff_cdd_one] at h
  exact h

end
end Brent.Paper2.Nonlinear.Receiving.Agent37CubicIdentity
