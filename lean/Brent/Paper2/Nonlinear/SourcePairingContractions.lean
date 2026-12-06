import Brent.Paper2.Nonlinear.PairingOpen
import Mathlib.Tactic.FieldSimp

/-! Sparse contractions of the original physical source with its
alternating form. The frame denominator cancels before any receiving
or weighted matrix products are expanded. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false

def pairedH0 (b : Base K) : M4 (K:=K) :=
  !![0,b.r*b.s*k b*(b.T+1)/2,
      -b.A*b.s*(b.T+1)*(b.T*b.r+1)/(4*(b.A+1)),
      b.r*(b.T+1)*(b.A*b.s+b.T)/(4*k b);
    b.r*b.s*(b.A+1)*(b.A-b.T)/2,0,
      -b.r*(b.A-b.T)*(b.A+b.T*b.s)/4,
      -b.r*(b.A+1)*(b.A-b.T)*(b.T+b.r)/(4*k b);
    0,0,0,0;
    b.r*(b.A*b.s+b.T)/(4*b.T),
      b.r*k b*(b.T+b.r)/(4*b.T),-b.r*k b/(8*b.T),0]

def pairedH1 (b : Base K) : M4 (K:=K) :=
  !![0,-b.r*b.s*(b.A-b.T)*k b/(2*b.A),
      b.s*(b.A-b.T)*(b.T*b.r+1)/(4*(b.A+1)),
      -b.r*(b.A-b.T)*(b.A*b.s+b.T)/(4*b.A*k b);
    b.r*b.s*(b.A+1)*(b.T+1)/2,0,
      -b.r*(b.A+b.T*b.s)*(b.T+1)/4,
      -b.r*(b.A+1)*(b.T+1)*(b.T+b.r)/(4*k b);
    b.s*(b.T*b.r+1)/4,-b.r*k b*(b.A+b.T*b.s)/(4*b.A),
      0,-b.r*(b.A+1)/(8*b.A);
    0,0,0,0]

/-- The full original H0 contraction, before any graph correction. -/
theorem omega_H0 (b : Base K) (u : UnitOpen b) :
    omega b*H b 0=pairedH0 b := by
  have hs := sourceDen_ne_zero b u
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [H,Hpoly,H0,omega,pairedH0,k,Matrix.mul_apply,Fin.sum_univ_succ] <;>
     field_simp [u.A,u.T,u.A1,u.k,hs] <;>
     (try simp only [sourceDen,k]) <;> ring)

/-- The full original H1 contraction, with its original source scale. -/
theorem omega_H1 (b : Base K) (u : UnitOpen b) :
    omega b*H b 1=pairedH1 b := by
  have hs := sourceDen_ne_zero b u
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [H,Hpoly,H1,omega,pairedH1,k,Matrix.mul_apply,Fin.sum_univ_succ] <;>
     field_simp [u.A,u.T,u.A1,u.k,hs] <;>
     (try simp only [sourceDen,k]) <;> ring)

end Brent.Paper2.Nonlinear.PhysicalSource
