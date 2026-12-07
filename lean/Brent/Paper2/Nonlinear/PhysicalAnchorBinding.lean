import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.OddRulingData
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic.FinCases

set_option Elab.async false

/-! Exact binding of rational-input.txt to the original source
at (A,T,t,r,v,k)=(3,5,2,3,2,-1), hence s=6,z=-6,w=117/32.
The matrices are recomputed from the factored source expressions. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open scoped BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def anchor : Base Rat := ⟨3,5,6,3,-6,117/32⟩
def archivedR (h : Fin 4) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => OddRuling.raw.getD (3+64*h.val+8*i.val+j.val) 0
def archivedOm : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => OddRuling.raw.getD (259+8*i.val+j.val) 0
def archivedZ : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => OddRuling.raw.getD (323+8*i.val+j.val) 0

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem R_binding : ∀ h : Fin 4, ∀ i j : Fin 8,
    R anchor h i j=archivedR h i j := by
  intro h
  fin_cases h <;> decide +kernel

theorem Om_binding : ∀ i j : Fin 8, Om anchor i j=archivedOm i j := by decide +kernel
theorem cg_binding : cg anchor=OddRuling.raw.getD 1 0 := by decide +kernel
theorem A_binding : anchor.A=OddRuling.raw.getD 0 0 := by decide +kernel

def donorInv := Residual.InverseReplay.inverse (D anchor 1)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem donorInv_entries : ∀ i j : Fin 8,
    (donorInv*D anchor 1) i j=(1 : Matrix (Fin 8) (Fin 8) Rat) i j := by decide +kernel

theorem donor_unit : (D anchor 1).det≠0 :=
  Residual.InverseReplay.det_nonzero _ (Matrix.ext donorInv_entries)

def X := D anchor 0*donorInv
def weighted := X*X-cg anchor • X-anchor.A • (1 : Matrix (Fin 8) (Fin 8) Rat)

def Z := (R anchor 1).transpose*Om anchor*weighted*D anchor 1

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem Z_binding : ∀ i j : Fin 8,
    Z i j=archivedZ i j := by
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pairing_at_anchor : ∀ h : Fin 4, ∀ i j : Fin 8,
    ((D anchor h).transpose*Om anchor*R anchor 1) i j=
      ((D anchor 1).transpose*Om anchor*R anchor h) i j := by
  intro h
  fin_cases h <;> decide +kernel

end Brent.Paper2.Nonlinear.PhysicalSource
