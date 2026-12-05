import Brent.Paper2.Residual.ActualAnchorMatrixOperations
import Brent.Paper2.Residual.ActualAnchorData
import Mathlib.Algebra.Field.ZMod

/-! Recompose the nine reference groups, including both divided
first-mode references and the four alternate-mode column divisions.
The alternate normalization uses the UNDIVIDED receiver in U. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def mode (g : Fin 9) : Nat := if g.val<5 then 0 else if g.val<7 then 1 else 2
def moving (g : Fin 9) : Bool := g.val==1 || g.val==2
def permute (m : Nat) (t : Slices) : Slices :=
  fun k i j => if m=0 then t k i j else if m=1 then t j k i else t j i k
def combine (g : Fin 9) (t : Slices) (k : Fin 4) : M :=
  cache (∑ i : I, W g k i • (permute (mode g) t) i)
def tt (g : Fin 9) (l : Fin 2) (k : Fin 4) : M := combine g (T l) k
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
    (G.Cinv*G.C) i j=(1 : M) i j := by
  intro g
  fin_cases g <;> decide +kernel
end Brent.Paper2.Residual.ActualAnchor
