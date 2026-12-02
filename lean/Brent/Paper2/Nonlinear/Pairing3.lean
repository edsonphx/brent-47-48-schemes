import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! All sixteen upper block entries of the exact alternating
pairing for slice 3. The proof is a rational identity in the
six independent source variables; no modular zero test. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pairing3 (b : Base K) (u : UnitOpen b) :
    lhs b 3=rhs b 3 := by
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  have hsr := u.sr
  have hsr1 := u.sr1
  have hz := u.z
  have hz1 := u.z1
  have hz2 := u.z2
  have hw := u.w
  have hwz := u.wz
  have hG := u.G
  have hden := sourceDen_ne_zero b u
  have hden' := sourceDen_ne_zero (flip b) u.flip
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lhs,rhs,leftBase,donor,receiver,omega,diag,E,Eprime,Eraw,
      H,Hpoly,H0,H1,flipT,oddSign,columnSign,pair,reflectScale,k,f,W,L,
      Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_succ] <;>
    simp only [flip] at * <;>
    field_simp [hA,hT,hA1,hk,hsr,hsr1,hz,hz1,hz2,hw,hwz,hG,
      hden,hden',G_flip,sourceDen,k,neg_add,neg_mul_neg] <;>
    simp -failIfUnchanged only [G,G0,k] <;> ring

end Brent.Paper2.Nonlinear.PhysicalSource
