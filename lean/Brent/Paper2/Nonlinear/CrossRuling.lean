import Brent.Paper2.Nonlinear.SmallDet
import Brent.Paper2.Nonlinear.OddRulingData
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Two-root cross coefficient operator, in both root orders and both
parity blocks, constructed from the exact rational source. The 160
unknowns are five coefficient matrices in each chart. The last 48 rows
are the common-ruling constraint and the diagonal first-jet constraint. -/
namespace Brent.Paper2.Nonlinear.CrossRuling
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
abbrev F := ZMod 1021
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
abbrev M (n : Nat) := Matrix (Fin n) (Fin n) F

def red (q : Rat) : F := (q.num : F)/(q.den : F)
def val (i : Nat) : F := red (OddRuling.raw.getD i 0)
def A : F := val 0
def cg : F := val 1
def p : F := val 2
def R (k : Fin 4) : M 8 := fun i j => val (3+64*k.val+8*i.val+j.val)
def Om : M 8 := fun i j => val (259+8*i.val+j.val)
def Z : M 8 := fun i j => val (323+8*i.val+j.val)

def cache {n : Nat} (a : M n) : M n :=
  let v := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => a i j
  fun i j => (v.getD i.val #[]).getD j.val 0

def inv {n : Nat} (a : M n) : M n :=
  let v := Residual.InverseReplay.inverseArray a
  fun i j => (v.getD i.val #[]).getD j.val 0

def block (a : M 8) (g : Fin 2) : M 4 :=
  fun i j => a (Fin.ofNat 8 (4*g.val+i.val)) (Fin.ofNat 8 (4*g.val+j.val))

def kron (a b : M 4) : M 16 := fun i j =>
  a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 (j.val/4))*
  b (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

def other (g : Fin 2) : Fin 2 := if g=0 then 1 else 0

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

def ell (o : Fin 2) : F := if o=0 then 837 else 849
def mu (o : Fin 2) : F := -(ell o+cg+A*p)/(1+p*ell o)
def leftRef (o : Fin 2) := ref (ell o)
def rightRef (o : Fin 2) := ref (mu o)

def points (o : Fin 2) : Fin 20 → F × F :=
  if o=0 then ![(3,66),(3,960),(4,81),(4,215),(6,344),(6,944),(8,469),(8,995),(10,334),(10,367),(14,99),(14,640),(17,167),(17,734),(19,179),(19,257),(20,321),(20,1018),(23,178),(23,746)]
  else ![(3,597),(3,860),(4,90),(4,940),(5,194),(5,1015),(21,34),(21,206),(23,178),(23,590),(25,596),(25,882),(26,434),(26,816),(27,480),(27,942),(30,169),(30,706),(31,164),(31,989)]

/-- Divided difference of the common characteristic quartic evaluated
on left and right multiplication. The characteristic coefficients
are computed from the actual matrix, not stored. -/
def projector (H J : M 8) (g : Fin 2) : M 16 :=
  let a := cache (H*J)
  let ap := block a g
  let am := block a (other g)
  let L := kron ap 1
  let R := kron 1 am.transpose
  -- The leading monic degree-four divided difference.
  let C4 : M 16 := ∑ i : Fin 4, L^i.val*R^(3-i.val)
  cache ((C4+∑ k : Fin 3,
    (SmallDet.coeff ap (k.val+1)) •
      (∑ i : Fin 3, if i.val≤k.val then
        L^i.val*R^(k.val-i.val) else 0))*kron 1 (block J (other g)).transpose)

def mon (c d : F) (k : Fin 5) : F := ![c,d,c*c,c*d,d*d] k

structure Sample where
  K : M 16
  P : M 16
  Q : M 16
  q : F
  c : F
  d : F

def sample (o g : Fin 2) (i : Fin 20) : Sample :=
  let (c,d) := points o i
  let a := leftRef o
  let b := rightRef o
  let H := cache (b.r+d • b.u)
  let J := cache (a.j0+c • a.j1)
  let Hs := cache (a.r+c • a.u)
  let Js := cache (b.j0+d • b.j1)
  ⟨cache (kron (block (H*J) g) (block (J*H) (other g)).transpose),
    projector H J g,projector Hs Js g,
    (1+a.s*c+a.b*c*c)*(1+b.s*d+b.b*d*d),c,d⟩

def pointRow (S : Sample) (i : Fin 48) (j : Fin 160) : F :=
  let ty := i.val/16
  let ch := j.val/80
  let k := Fin.ofNat 5 (j.val/16)
  let t := Fin.ofNat 16 i.val
  let e := Fin.ofNat 16 j.val
  let m := mon S.c S.d k
  if ty=0 then
    if ch=0 then if e=t then m*S.q else 0 else m*S.K t e
  else if ty=1 then
    if ch=0 then m*S.P t e else 0
  else if ch=1 then m*S.Q t e else 0

def rulingRow (o g : Fin 2) (i : Fin 16) (j : Fin 160) : F :=
  if j.val=i.val then SmallDet.det4 (block (leftRef o).r g)
  else if j.val=96+i.val then -SmallDet.det4 (block (rightRef o).r g) else 0

def diagonalRow (o : Fin 2) (i : Fin 32) (j : Fin 160) : F :=
  if i.val/16=j.val/80 ∧ i.val%16=j.val%16 then
    mon (ell o/A) (mu o/A) (Fin.ofNat 5 (j.val/16))
  else 0

def operator (o g : Fin 2) : Matrix (Fin 1008) (Fin 160) F := fun i j =>
  if i.val<960 then
    pointRow (sample o g (Fin.ofNat 20 (i.val/48))) (Fin.ofNat 48 i.val) j
  else if i.val<976 then rulingRow o g (Fin.ofNat 16 (i.val-960)) j
  else diagonalRow o (Fin.ofNat 32 (i.val-976)) j

def selected : Fin 160 → Fin 1008 := ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,96,97,98,99,100,101,102,103,104,105,106,107,108,109,110,111,112,113,114,115,144,145,146,147,148,149,150,151,152,153,154,155,156,157,158,159,160,161,162,163,192,193,194,195,196,197,198,199,200,201,202,203,204,205,206,207,208,209,210,211,240,241,242,243,244,245,246,247,248,249,250,251,256,257,258,259,288,289,290,291,292,293,294,295,296,297,298,299,304,305,306,307,960,961,962,963,964,965,966,967,968,969,970,971,972,973,974,975,977,978,979,980,982,983,984,985,987,988,989,990]
def minor (o g : Fin 2) : M 160 := (operator o g).submatrix selected id

theorem root_checks : ∀ o : Fin 2,
    ell o*ell o+cg*ell o-A=0 ∧ mu o*mu o+cg*mu o-A=0 ∧ ell o≠mu o := by decide +kernel

theorem denominator_units : ∀ i : Fin 399, ((OddRuling.raw.getD i.val 0).den : F)≠0 := by
  have h : OddRuling.raw.all (fun q => decide (¬ 1021 ∣ q.den)) = true := by
    decide +kernel
  intro i
  have hi : i.val < OddRuling.raw.size := by
    change i.val < 399
    exact i.isLt
  have hn : ¬ 1021 ∣ (OddRuling.raw[i.val]'hi).den :=
    of_decide_eq_true (Array.all_eq_true.mp h i.val hi)
  simpa only [Array.getElem_eq_getD (0 : Rat), ne_eq, ZMod.natCast_eq_zero_iff] using hn

end Brent.Paper2.Nonlinear.CrossRuling
