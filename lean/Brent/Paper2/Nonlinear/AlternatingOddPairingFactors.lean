import Brent.Paper2.Nonlinear.AlternatingEvenPairingFactors
import Brent.Paper2.Nonlinear.EvenBoundaryDet
import Mathlib.Tactic.Module

/-! Sparse exact source factors for the two odd alternating pairings.
The transpose uses the original simultaneous s,r reversal; all odd
row and column signs are retained from the physical coefficients. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def omegaH2 (b : Base K) : M4 (K:=K) :=
  !![0,
      b.r*b.s*(b.A + b.T^2)*(b.T - 1)/2,
      -b.A*b.s*(b.T - 1)*(b.T*b.r - 1)/(4*(b.A + 1)),
      b.r*(b.T - 1)*(b.A*b.s - b.T)/(4*(b.A + b.T^2));
     -b.r*b.s*(b.A + 1)*(b.A + b.T)/2,
      0,
      b.r*(-b.A + b.T*b.s)*(b.A + b.T)/4,
      b.r*(b.A + 1)*(b.A + b.T)*(-b.T + b.r)/(4*(b.A + b.T^2));
     0,
      0,
      0,
      0;
     -b.r*(b.A*b.s - b.T)/(4*b.T),
      -b.r*(b.A + b.T^2)*(-b.T + b.r)/(4*b.T),
      -b.r*(b.A + b.T^2)/(8*b.T),
      0]

def omegaH3 (b : Base K) : M4 (K:=K) :=
  !![0,
      b.r*b.s*(b.A + b.T)*(b.A + b.T^2)/(2*b.A),
      -b.s*(b.A + b.T)*(b.T*b.r - 1)/(4*(b.A + 1)),
      b.r*(b.A + b.T)*(b.A*b.s - b.T)/(4*b.A*(b.A + b.T^2));
     b.r*b.s*(b.A + 1)*(b.T - 1)/2,
      0,
      -b.r*(-b.A + b.T*b.s)*(b.T - 1)/4,
      -b.r*(b.A + 1)*(-b.T + b.r)*(b.T - 1)/(4*(b.A + b.T^2));
     b.s*(b.T*b.r - 1)/4,
      -b.r*(-b.A + b.T*b.s)*(b.A + b.T^2)/(4*b.A),
      0,
      b.r*(b.A + 1)/(8*b.A);
     0,
      0,
      0,
      0]

def oddGram2 (b : Base K) : M4 (K:=K) :=
  !![0,
      -b.r*b.s*(b.A + b.T)*(b.A + b.T^2)*(b.T + 1)/(8*b.T),
      b.A*b.s*(b.A + b.T)*(b.T^2*b.r - 1)/(16*b.T*(b.A + 1)),
      -b.r*(b.T + 1)*(b.A^2*b.s - b.T^2)/(16*b.T*(b.A + b.T^2));
     -b.r*b.s*(b.A - b.T)*(b.A + b.T^2)*(b.T - 1)/(8*b.T),
      0,
      -b.r*(b.A + b.T^2)*(b.A^2 + b.T^2*b.s)*(b.T - 1)/(16*b.T*(b.A + 1)),
      -b.r*(b.A - b.T)*(b.T^2 + b.r)/(16*b.T);
     b.A*b.s*(b.A - b.T)*(b.T^2*b.r - 1)/(16*b.T*(b.A + 1)),
      b.r*(b.A + b.T^2)*(b.A^2 + b.T^2*b.s)*(b.T + 1)/(16*b.T*(b.A + 1)),
      0,
      b.r*(b.A - b.T)*(b.T + 1)/(32*b.T);
     -b.r*(b.T - 1)*(b.A^2*b.s - b.T^2)/(16*b.T*(b.A + b.T^2)),
      b.r*(b.A + b.T)*(b.T^2 + b.r)/(16*b.T),
      -b.r*(b.A + b.T)*(b.T - 1)/(32*b.T),
      0]

def oddGram3 (b : Base K) : M4 (K:=K) :=
  !![0,
      0,
      b.A*b.s*(b.T*b.r + 1)/(8*(b.A + 1)),
      0;
     0,
      0,
      -b.r*(b.A + b.T^2)*(b.A + b.T*b.s)/(8*(b.A + 1)),
      0;
     0,
      0,
      0,
      0;
     -b.r*(b.A*b.s - b.T)/(8*(b.A + b.T^2)),
      -b.r*(-b.T + b.r)/8,
      -b.r/8,
      0]

local macro "prove_odd_source_factor " b:ident " using " u:ident : tactic =>
  `(tactic| (
    have hA := ($u).A
    have hT := ($u).T
    have hA1 := ($u).A1
    have hk := ($u).k
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Hpoly,H0,H1,flip,flipT,oddSign,columnSign,omega,omegaH0,omegaH2,omegaH3,
        oddGram2,oddGram3,sourceDen,k,Matrix.mul_apply,Matrix.transpose_apply,
        Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
        smul_eq_mul,Fin.sum_univ_succ] <;>
      field_simp [hA,hT,hA1,hk] <;> ring <;> simp -failIfUnchanged only [or_true]))

private theorem omegaH2_cleared (b : Base K) (u : UnitOpen b) :
    omega b*Hpoly b 2=sourceDen b • omegaH2 b := by
  prove_odd_source_factor b using u

private theorem omegaH3_cleared (b : Base K) (u : UnitOpen b) :
    omega b*Hpoly b 3=sourceDen b • omegaH3 b := by
  prove_odd_source_factor b using u

theorem H2_scalar (b : Base K) : H b 2=(sourceDen b)⁻¹ • Hpoly b 2 := by
  ext i j
  simp only [H,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem H3_scalar (b : Base K) : H b 3=(sourceDen b)⁻¹ • Hpoly b 3 := by
  ext i j
  simp only [H,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem omega_H2_sparse (b : Base K) (u : UnitOpen b) :
    omega b*H b 2=omegaH2 b := by
  rw [H2_scalar,Matrix.mul_smul,omegaH2_cleared b u,smul_smul,
    inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

theorem omega_H3_sparse (b : Base K) (u : UnitOpen b) :
    omega b*H b 3=omegaH3 b := by
  rw [H3_scalar,Matrix.mul_smul,omegaH3_cleared b u,smul_smul,
    inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

private theorem oddGram2_cleared (b : Base K) (u : UnitOpen b) :
    -((Hpoly (flip b) 2).transpose*omegaH0 (flip b))+
      b.A • ((H1 b).transpose*omegaH3 b)=sourceDen b • oddGram2 b := by
  prove_odd_source_factor b using u

private theorem oddGram3_cleared (b : Base K) (u : UnitOpen b) :
    -((Hpoly (flip b) 3).transpose*omegaH0 (flip b))-
      (H1 b).transpose*omegaH2 b=sourceDen b • oddGram3 b := by
  prove_odd_source_factor b using u

theorem odd_gram2_sparse (b : Base K) (u : UnitOpen b) :
    (H (flip b) 2).transpose*omega (flip b)*H (flip b) 0+
      b.A • ((H b 1).transpose*omega b*H b 3)=oddGram2 b := by
  rw [mul_assoc,mul_assoc,omega_H0_sparse (flip b) u.flip,omega_H3_sparse b u]
  calc
    _ = (sourceDen b)⁻¹ •
        (-((Hpoly (flip b) 2).transpose*omegaH0 (flip b))+
          b.A • ((H1 b).transpose*omegaH3 b)) := by
      rw [H2_scalar,H1_scalar,sourceDen_flip,inv_neg,
        Matrix.transpose_smul,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul]
      module
    _ = _ := by
      rw [oddGram2_cleared b u,smul_smul,
        inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

theorem odd_gram3_sparse (b : Base K) (u : UnitOpen b) :
    (H (flip b) 3).transpose*omega (flip b)*H (flip b) 0-
      (H b 1).transpose*omega b*H b 2=oddGram3 b := by
  rw [mul_assoc,mul_assoc,omega_H0_sparse (flip b) u.flip,omega_H2_sparse b u]
  calc
    _ = (sourceDen b)⁻¹ •
        (-((Hpoly (flip b) 3).transpose*omegaH0 (flip b))-
          (H1 b).transpose*omegaH2 b) := by
      rw [H3_scalar,H1_scalar,sourceDen_flip,inv_neg,
        Matrix.transpose_smul,Matrix.transpose_smul,Matrix.smul_mul,Matrix.smul_mul]
      module
    _ = _ := by
      rw [oddGram3_cleared b u,smul_smul,
        inv_mul_cancel₀ (sourceDen_ne_zero b u),one_smul]

end Brent.Paper2.Nonlinear.PhysicalSource
