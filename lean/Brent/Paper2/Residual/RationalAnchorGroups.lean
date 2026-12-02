import Brent.Paper2.Residual.RationalNormal
import Brent.Paper2.Residual.ActualAnchorRank84

/-! Rational reference frames with the original H and reflected
coefficients and all four alternate-mode normalizations. The normal
is reconstructed from the physical Jacobian, not fitted to Q. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Nonlinear.Receiving (cache inv)
local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩

def W (g : Fin 9) (k : Fin 4) (i : I) : Rat :=
  if g=3 then
    (!![1,1,0,0,-23539650/163231792,-445404726/163231792,0,0;
       0,1,0,0,7357125/163231792,30896775/163231792,0,0;
       0,0,1,0,0,0,-10298925/16788349,-28427022/16788349;
       0,0,0,1,0,0,-24050625/33576698,92749725/33576698] :
       Matrix (Fin 4) I Rat) k i
  else if g=4 then
    (!![1,0,0,0,0,-3,0,0;0,1,0,0,1,0,0,0;
       0,0,1,0,0,0,0,-3;0,0,0,1,0,0,1,-3] : Matrix (Fin 4) I Rat) k i
  else
    if g=0 then (if i.val=k.val+4 then 1 else 0)
    else if g.val<3 then (if i.val=k.val then 1 else 0)
    else
      let j := if g=5 ∨ g=7 then 0 else 2
      if k=0 then (if i.val=j then 1 else if i.val=j+1 then -1 else 0)
      else if k=1 then (if i.val=j+1 then 1 else 0)
      else if k=2 then (if i.val=j+4 then 1 else 0)
      else (if i.val=j+5 then 1 else 0)

theorem W_binding : ∀ g : Fin 9, ∀ k : Fin 4, ∀ i : I,
    RationalReduction.good (p:=3943) (W g k i) ∧
      RationalReduction.red (p:=3943) (W g k i)=ActualAnchor.W g k i := by decide

def inverse {n : Nat} (a : Matrix (Fin n) (Fin n) Rat) := inv a

def mode (g : Fin 9) : Nat := if g.val<5 then 0 else if g.val<7 then 1 else 2
def moving (g : Fin 9) : Bool := g.val==1 || g.val==2
def permute (m : Nat) (t : Slices) : Slices :=
  fun k i j => if m=0 then t k i j else if m=1 then t j k i else t j i k
def combine (g : Fin 9) (t : Slices) (k : Fin 4) : M :=
  cache (∑ i : I, W g k i • (permute (mode g) t) i)
def tt (g : Fin 9) (l : Fin 2) (k : Fin 4) : M := combine g (T l) k
def normalReceiver (k : I) : M :=
  if h : k.val<4 then velocity 0 ⟨k.val,h⟩ else 0
def regularReceiver (g : Fin 9) (k : Fin 4) : M :=
  if g=1 then velocity 0 k else if g=2 then velocity 1 k
  else if mode g=0 then tt g 0 k
  else fun i j => if j.val<4 then combine g normalReceiver k i j else tt g 0 k i j
structure Group where
  Yinv : M
  Rinv : M
  Sinv : M
  Binv : M
  Cinv : M
  Y : Fin 4 → M
  R : Fin 4 → M
  S : Fin 4 → M
  a : M
  b : M
  c : M
  X : M
  Z : M
  C : M
  D : M
  B : M
def group (g : Fin 9) : Group :=
  let Y := fun k => cache (tt g 0 k+tt g 1 k)
  let R := regularReceiver g
  let S := tt g 1
  let Yi := inverse (Y 0)
  let Ri := inverse (R 0)
  let Si := inverse (S 0)
  let A := fun k => cache (Y k*Yi)
  let F0 := fun k => cache (R k*Ri)
  let F1 := fun k => cache (S k*Si)
  let B := fun k => cache (F0 k-F1 k)
  let Bi := inverse (B 2)
  let X := cache (B 1*Bi)
  let Z := cache (B 3*Bi)
  let U := cache ((if moving g then R 0 else tt g 0 0)*Yi)
  let V := if moving g then 1 else cache (1-U)
  let C := cache (B 2*(V*F0 2*U-U*F1 2*V))
  let D := cache (B 2*(if moving g then F0 2 else V*F0 2+U*F1 2)*Bi)
  ⟨Yi,Ri,Si,Bi,inverse C,Y,R,S,A 1,A 2,A 3,X,Z,C,D,B 2⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem reference_inverses : ∀ g : Fin 9, ∀ i j : I,
    let G := group g
    (G.Yinv*G.Y 0) i j=(1 : M) i j ∧
    (G.Rinv*G.R 0) i j=(1 : M) i j ∧
    (G.Sinv*G.S 0) i j=(1 : M) i j ∧
    (G.Binv*G.B) i j=(1 : M) i j ∧
    (G.Cinv*G.C) i j=(1 : M) i j := by decide +kernel

end Brent.Paper2.Residual.RationalAnchor
