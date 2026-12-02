import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! Sparse exact factors for the even alternating source pairing.
The common source denominator is cancelled before the independent
graph fractions are introduced. All six physical parameters remain
free; the identities below use only the original open conditions. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def omegaH0 (b : Base K) : M4 (K:=K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  !![0,r*s*k*(T+1)/2,-A*s*(T+1)*(T*r+1)/(4*(A+1)),
       r*(T+1)*(A*s+T)/(4*k);
     r*s*(A+1)*(A-T)/2,0,-r*(A-T)*(A+T*s)/4,
       -r*(A+1)*(A-T)*(T+r)/(4*k);
     0,0,0,0;
     r*(A*s+T)/(4*T),r*k*(T+r)/(4*T),-r*k/(8*T),0]

def omegaH1 (b : Base K) : M4 (K:=K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  !![0,-r*s*(A-T)*k/(2*A),s*(A-T)*(T*r+1)/(4*(A+1)),
       -r*(A-T)*(A*s+T)/(4*A*k);
     r*s*(A+1)*(T+1)/2,0,-r*(A+T*s)*(T+1)/4,
       -r*(A+1)*(T+1)*(T+r)/(4*k);
     s*(T*r+1)/4,-r*k*(A+T*s)/(4*A),0,-r*(A+1)/(8*A);
     0,0,0,0]

def evenGram (b : Base K) : M4 (K:=K) :=
  let A := b.A; let T := b.T; let s := b.s; let r := b.r
  let k := A+T^2
  let a := r*s*(A-T)*k*(T+1)/(8*T)
  let c := -A*s*(A-T)*(T^2*r+1)/(16*T*(A+1))
  let d := r*(T+1)*(A^2*s-T^2)/(16*T*k)
  let e := -r*k*(-A^2+T^2*s)*(T+1)/(16*T*(A+1))
  let f := r*(A-T)*(T^2+r)/(16*T)
  let g := -r*(A-T)*(T+1)/(32*T)
  !![0,a,c,d;-a,0,e,f;-c,-e,0,g;-d,-f,-g,0]

private theorem omegaH0_cleared (b : Base K) (u : UnitOpen b) :
    omega b*H0 b=sourceDen b • omegaH0 b := by
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega,H0,omegaH0,sourceDen,k,Matrix.mul_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]

private theorem omegaH1_cleared (b : Base K) (u : UnitOpen b) :
    omega b*H1 b=sourceDen b • omegaH1 b := by
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [omega,H1,omegaH1,sourceDen,k,Matrix.mul_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]

theorem H0_scalar (b : Base K) : H b 0=(sourceDen b)⁻¹ • H0 b := by
  ext i j
  simp [H,Hpoly,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem H1_scalar (b : Base K) : H b 1=(sourceDen b)⁻¹ • H1 b := by
  ext i j
  simp [H,Hpoly,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- The full third row vanishes before any graph scalar is expanded. -/
theorem omega_H0_sparse (b : Base K) (u : UnitOpen b) :
    omega b*H b 0=omegaH0 b := by
  rw [H0_scalar,Matrix.mul_smul,omegaH0_cleared b u,smul_smul,
    inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

/-- The full fourth row vanishes before any graph scalar is expanded. -/
theorem omega_H1_sparse (b : Base K) (u : UnitOpen b) :
    omega b*H b 1=omegaH1 b := by
  rw [H1_scalar,Matrix.mul_smul,omegaH1_cleared b u,smul_smul,
    inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

private theorem evenGram_cleared (b : Base K) (u : UnitOpen b) :
    (H0 b).transpose*omegaH0 b+b.A • ((H1 b).transpose*omegaH1 b)=
      sourceDen b • evenGram b := by
  have hA := u.A
  have hT := u.T
  have hA1 := u.A1
  have hk := u.k
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H0,H1,omegaH0,omegaH1,evenGram,sourceDen,k,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.smul_apply,Matrix.add_apply,
      smul_eq_mul,Fin.sum_univ_succ] <;>
    field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]

/-- The entire pure-source quadratic contribution collapses to six
short alternating entries; no graph variable occurs in this factor. -/
theorem even_gram_sparse (b : Base K) (u : UnitOpen b) :
    (H b 0).transpose*omega b*H b 0+
      b.A • ((H b 1).transpose*omega b*H b 1)=evenGram b := by
  rw [mul_assoc,mul_assoc,omega_H0_sparse b u,omega_H1_sparse b u,
    H0_scalar,H1_scalar,Matrix.transpose_smul,Matrix.transpose_smul,
    Matrix.smul_mul,Matrix.smul_mul,
    smul_comm b.A (sourceDen b)⁻¹,← smul_add,evenGram_cleared b u,
    smul_smul,inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

end Brent.Paper2.Nonlinear.PhysicalSource
