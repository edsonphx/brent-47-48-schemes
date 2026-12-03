import Brent.Paper2.Spectral.RelativeReference101
import Brent.Paper2.Spectral.BlockDilation
import Brent.Paper2.Residual.CommutatorVariation

/-! A concrete regularized moving reference at the undeformed
reference section. The normal lift satisfies the first-order total
commutator conditions, rather than being an arbitrary frame velocity.
This sample has spectral Jacobian rank 44, not the 46 of the paper's
u=1 chart. All assertions here concern F_101 only. -/
namespace Brent.Paper2.Spectral.RelativeMoving101
open RelativeReference101
open scoped BigOperators
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def w : Matrix (Fin 4) I F :=
  !![27,1,0,48,0,0,0,0;58,22,0,47,0,0,0,0;
     0,0,0,0,91,1,0,72;0,0,0,0,59,92,0,60]
def dw : Matrix (Fin 4) I F :=
  !![76,19,45,34,0,0,0,0;73,4,1,70,0,0,0,0;
     0,0,0,0,16,78,36,45;0,0,0,0,54,58,56,79]

def combine (s : I → M) (v : I → F) : M := ∑ k : I, v k • s k

def Y (k : Fin 4) : M := combine (slice 1) (w k)
def R (k : Fin 4) : M :=
  combine (derivative 0) (w k)+combine (slice 0) (dw k)

def Yinv := Residual.InverseReplay.inverse (Y 0)
def Rinv := Residual.InverseReplay.inverse (R 0)

def target (i : Fin 3) : M := Y i.succ*Yinv
def receiver (i : Fin 3) : M := R i.succ*Rinv
def B (i : Fin 3) : M := receiver i-target i
def Binv := Residual.InverseReplay.inverse (B 1)
def U := R 0*Yinv
def C := B 1*(receiver 1*U-U*target 1)
def Cinv := Residual.InverseReplay.inverse C
def X := B 0*Binv
def Z := B 2*Binv

theorem annihilates_receiver : ∀ k : Fin 4, ∀ i j : I,
    combine (slice 0) (w k) i j=0 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem units_entries : ∀ i j : I,
    (Yinv*Y 0) i j=(1 : M) i j ∧
    (Rinv*R 0) i j=(1 : M) i j ∧
    (Binv*B 1) i j=(1 : M) i j ∧
    (Cinv*C) i j=(1 : M) i j := by decide +kernel

def dY (k : Fin 4) : M := combine (fun i => slice 0 i+slice 1 i) (dw k)
def dtarget (i : Fin 3) : M := (dY i.succ-target i*dY 0)*Yinv

def dcomm (i j : Fin 3) : M :=
  bracket (dtarget i) (target j)+bracket (target i) (dtarget j)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lift_preserves_commutation : ∀ i j : Fin 3, ∀ a b : I,
    dcomm i j a b=0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem spectral_equations : ∀ i j : I,
    bracket X Z i j=0 ∧
      CommutatorVariation.transfer (target 0) (target 1) (target 2) X Z i j=0 := by decide +kernel

end Brent.Paper2.Spectral.RelativeMoving101
