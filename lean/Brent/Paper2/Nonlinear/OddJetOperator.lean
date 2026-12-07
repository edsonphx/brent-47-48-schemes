import Brent.Paper2.Nonlinear.CrossRuling
import Mathlib.Tactic.NormNum.Prime

/-! The first-jet coefficient operator of odd_derivative2.cpp,
at BOTH simple graph roots. Unlike OddRuling, the last 64 rows
evaluate the first jet at the actual diagonal rather than using
the quadratic ruling identity (which is only deduced afterwards).
All source fractions are the original rational-input.txt entries. -/
namespace Brent.Paper2.Nonlinear.OddJet
open scoped BigOperators
open CrossRuling (F M A cg p R Om Z cache inv block kron ell mu leftRef rightRef)
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩

def mix (i : Fin 3) (j : Fin 4) : F :=
  CrossRuling.val (387+4*i.val+j.val)

def el (o : Fin 2) : F :=
  (mu o*mix 0 0-mix 2 0)/(mu o-ell o)
def em (o : Fin 2) : F :=
  (mix 2 0-ell o*mix 0 0)/(mu o-ell o)

def mon (c d : F) (ch : Nat) (k : Fin 7) : F :=
  ![c,d,c*c,c*d,d*d,if ch=0 then c^3 else d^3,c*d*d] k

def comm (a : M 4) : M 16 := kron a 1-kron 1 a.transpose

structure Sample where
  K : Fin 2 → M 16
  T : Fin 2 → M 16
  Ts : Fin 2 → M 16
  traceRows : Fin 2 → Fin 4 → M 8
  qm : F
  c : F
  d : F

def sample (o : Fin 2) (i : Fin 12) : Sample :=
  let (c,d) := CrossRuling.points o (Fin.castLE (by decide : 12≤20) i)
  let a := leftRef o
  let b := rightRef o
  let J := cache (a.j0+c • a.j1)
  let Js := cache (b.j0+d • b.j1)
  let AA := cache ((b.r+d • b.u)*J)
  let AS := cache ((a.r+c • a.u)*Js)
  ⟨fun g => cache (kron (block AA g) 1),
    fun g => cache (comm (block AA g)*kron 1 (block J g).transpose),
    fun g => cache (comm (block AS g)*kron 1 (block Js g).transpose),
    fun ch i => cache ((if ch=0 then J*AA^i.val else Js*AS^i.val).transpose),
    1+b.s*d+b.b*d*d,c,d⟩

def pointRow (S : Sample) (i : Fin 104) (j : Fin 448) : F :=
  let g : Fin 2 := Fin.ofNat 2 (j.val/224)
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  let e := Fin.ofNat 16 j.val
  let mo := mon S.c S.d ch k
  if i.val<96 then
    let gr := i.val/48
    let ty := i.val/16%3
    let t := Fin.ofNat 16 i.val
    if g.val≠gr then 0
    else if ty=0 then
      if ch=0 then if t=e then S.qm*mo else 0
      else -(S.K g t e*mo)
    else if ty=1 then
      if ch=0 then S.T g t e*mo else 0
    else if ch=1 then S.Ts g t e*mo else 0
  else
    let chart := (i.val-96)/4
    let power := Fin.ofNat 4 (i.val-96)
    if ch≠chart then 0
    else mo*S.traceRows (Fin.ofNat 2 chart) power
      (Fin.ofNat 8 (4*g.val+e.val/4)) (Fin.ofNat 8 (4*g.val+e.val%4))

def evalRow (c d : F) (i : Fin 64) (j : Fin 448) (leading : Bool) : F :=
  let g := j.val/224
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  if i.val/32=g ∧ i.val/16%2=ch ∧ i.val%16=j.val%16 then
    if leading && decide (k.val<5) then 0 else mon c d ch k
  else 0

def boundaryPoints (o : Fin 2) : Fin 2 → F × F :=
  if o=0 then ![(583,456),(674,945)] else ![(456,583),(945,674)]

def rulingRow (o : Fin 2) (i : Fin 32) (j : Fin 448) : F :=
  let g : Fin 2 := Fin.ofNat 2 (i.val/16)
  let ch := j.val/112%2
  let k := j.val/16%7
  let row := Fin.ofNat 4 (i.val/4)
  let col := Fin.ofNat 4 i.val
  let t := Fin.ofNat 4 (j.val/4)
  let a := (leftRef o).r
  let b := (rightRef o).r
  if g.val≠j.val/224 ∨ col≠Fin.ofNat 4 j.val then 0
  else if ch=0 ∧ k=5 then
    (1+p*ell o)*SmallDet.det4 (block a g)*block (a.transpose*Om) g row t
  else if ch=1 ∧ k=5 then
    -((1+p*mu o)*SmallDet.det4 (block b g)*block (b.transpose*Om) g row t)
  else 0

def operator (o : Fin 2) : Matrix (Fin 1536) (Fin 448) F :=
  let samples := Array.ofFn (sample o)
  fun i j =>
    if i.val<1248 then
      pointRow (samples.getD (i.val/104) (sample o 0)) (Fin.ofNat 104 i.val) j
    else if i.val<1376 then
      let (c,d) := boundaryPoints o (Fin.ofNat 2 ((i.val-1248)/64))
      evalRow c d (Fin.ofNat 64 (i.val-1248)) j false
    else if i.val<1440 then evalRow (em o) (-el o) (Fin.ofNat 64 (i.val-1376)) j true
    else if i.val<1472 then rulingRow o (Fin.ofNat 32 (i.val-1440)) j
    else evalRow (ell o/A) (mu o/A) (Fin.ofNat 64 (i.val-1472)) j false

set_option maxRecDepth 16384 in
def selected : Fin 448 → Fin 1536 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,96,97,98,99,104,105,106,107,108,109,110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125,126,127,128,129,130,131,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,200,201,202,203,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,228,229,230,231,232,233,234,235,256,257,258,259,260,261,262,263,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,282,283,304,305,306,307,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,408,409,410,411,416,417,418,419,420,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,442,443,464,465,466,467,468,469,470,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,491,512,513,514,515,520,521,522,523,524,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,542,543,544,545,546,547,568,569,570,571,572,573,574,575,576,577,578,579,580,581,582,583,584,585,586,587,588,589,590,591,592,593,594,595,616,617,618,619,624,625,626,627,628,629,630,631,632,633,634,635,636,637,638,639,640,641,642,643,644,645,646,647,648,649,650,651,672,673,674,675,676,677,678,679,680,681,682,683,684,685,686,687,688,689,690,691,692,693,694,695,696,697,698,699,720,721,722,723,728,729,730,731,732,733,734,735,736,737,738,739,740,741,742,743,744,745,746,747,748,1248,1249,1250,1312,1376,1440,1472]

def minor (o : Fin 2) : M 448 := (operator o).submatrix selected id

set_option maxRecDepth 16384 in
theorem scalar_values : el 0=848 ∧ em 0=360 ∧ el 1=360 ∧ em 1=848 := by
  decide +kernel

end Brent.Paper2.Nonlinear.OddJet
