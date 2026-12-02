import Brent.Paper2.Nonlinear.SmallDet
import Brent.Paper2.Nonlinear.OddRulingData
import Brent.Paper2.Residual.GaussianInverseProgram
import Mathlib.Tactic.NormNum

/-! The actual 448-column odd--odd coefficient operator. The seven
coefficients in each of four blocks are the two reduced cubics in
each grade. The 1504 rows reproduce the original operator order. -/
namespace Brent.Paper2.Nonlinear.OddRuling
open scoped BigOperators
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def cache {n : Nat} (a : M n) : M n :=
  let v := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => a i j
  fun i j => (v.getD i.val #[]).getD j.val 0
def inv {n : Nat} (a : M n) : M n :=
  let v := Residual.InverseReplay.inverseArray a
  fun i j => (v.getD i.val #[]).getD j.val 0
def block (a : M 8) (g : Nat) : M 4 :=
  fun i j => a (Fin.ofNat 8 (4*g+i.val)) (Fin.ofNat 8 (4*g+j.val))
def kron (a b : M 4) : M 16 := fun i j =>
  a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 (j.val/4))*
  b (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
def comm (a : M 4) : M 16 := kron a 1-kron 1 a.transpose

structure Ref where
  r : M 8
  u : M 8
  j0 : M 8
  j1 : M 8
  s : F
  b : F
def ref (x : F) : Ref :=
  let r := cache (R 0+x • R 1)
  let u := cache (inv (cache (r.transpose*Om))*Z)
  let j0 := inv r
  let a := cache (u*j0)
  let s := (∑ i : Fin 4, a (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))/2
  let b := (s • a-a*a) 0 0
  let j1 := cache (j0*(s • (1 : M 8)-a))
  ⟨r,u,j0,j1,s,b⟩
def leftRef := ref ell
def rightRef := ref mu
def el : F := (mu*mix 0 0-mix 2 0)/(mu-ell)
def em : F := (mix 2 0-ell*mix 0 0)/(mu-ell)
def mon (c d : F) (ch : Nat) (k : Fin 7) : F :=
  ![c,d,c*c,c*d,d*d,if ch=0 then c*c*c else d*d*d,c*d*d] k

structure Sample where
  J : M 8
  Js : M 8
  AA : M 8
  AS : M 8
  qm : F
  c : F
  d : F
def sample (i : Fin 12) : Sample :=
  let (c,d) := points i
  let a := leftRef
  let b := rightRef
  let J := cache (a.j0+c • a.j1)
  let Js := cache (b.j0+d • b.j1)
  ⟨J,Js,cache ((b.r+d • b.u)*J),cache ((a.r+c • a.u)*Js),
    1+b.s*d+b.b*d*d,c,d⟩

def pointRow (S : Sample) (i : Fin 104) (j : Fin 448) : F :=
  let g := j.val/224
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  let e := Fin.ofNat 16 j.val
  let mo := mon S.c S.d ch k
  if i.val<96 then
    let gr := i.val/48
    let ty := i.val/16%3
    let t := Fin.ofNat 16 i.val
    if g≠gr then 0
    else if ty=0 then
      if ch=0 then if t=e then S.qm*mo else 0
      else -(kron (block S.AA g) 1 t e*mo)
    else if ty=1 then
      if ch=0 then (comm (block S.AA g)*kron 1 (block S.J g).transpose) t e*mo else 0
    else
      if ch=1 then (comm (block S.AS g)*kron 1 (block S.Js g).transpose) t e*mo else 0
  else
    let chart := (i.val-96)/4
    let power := (i.val-96)%4
    if ch≠chart then 0
    else
      let L := (if chart=0 then S.J*S.AA^power else S.Js*S.AS^power).transpose
      mo*L (Fin.ofNat 8 (4*g+e.val/4)) (Fin.ofNat 8 (4*g+e.val%4))

def evalRow (c d : F) (i : Fin 64) (j : Fin 448) (leading : Bool) : F :=
  let g := j.val/224
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  if i.val/32=g ∧ i.val/16%2=ch ∧ i.val%16=j.val%16 then
    if leading && decide (k.val<5) then 0 else mon c d ch k
  else 0

def rulingRow (quadratic : Bool) (i : Fin 32) (j : Fin 448) : F :=
  let g := i.val/16
  let ch := j.val/112%2
  let k := j.val/16%7
  let row := Fin.ofNat 4 (i.val/4)
  let col := Fin.ofNat 4 i.val
  let t := Fin.ofNat 4 (j.val/4)
  let a := leftRef.r
  let b := rightRef.r
  if g≠j.val/224 ∨ col≠Fin.ofNat 4 j.val then 0
  else if ch=0 ∧ k=(if quadratic then 2 else 5) then
    (if quadratic then 1 else 1+p*ell)*SmallDet.det4 (block a g)*
      block (a.transpose*Om) g row t
  else if ch=1 ∧ k=(if quadratic then 4 else 5) then
    -((if quadratic then 1 else 1+p*mu)*SmallDet.det4 (block b g)*
      block (b.transpose*Om) g row t)
  else 0

def operatorEntry (i : Fin 1504) (j : Fin 448) : F :=
  if i.val<1248 then
    pointRow (sample (Fin.ofNat 12 (i.val/104))) (Fin.ofNat 104 i.val) j
  else if i.val<1376 then
    let (c,d) := boundaryPoints (Fin.ofNat 2 ((i.val-1248)/64))
    evalRow c d (Fin.ofNat 64 (i.val-1248)) j false
  else if i.val<1440 then evalRow em (-el) (Fin.ofNat 64 (i.val-1376)) j true
  else if i.val<1472 then rulingRow false (Fin.ofNat 32 (i.val-1440)) j
  else rulingRow true (Fin.ofNat 32 (i.val-1472)) j

def operator : Matrix (Fin 1504) (Fin 448) F := operatorEntry
def minor : M 448 := operator.submatrix selected id

end Brent.Paper2.Nonlinear.OddRuling
