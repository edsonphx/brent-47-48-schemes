import Brent.Paper2.Nonlinear.OddJetRank

/-! Ring-generic 448-column first-jet operator. The sample matrices and
weighted ruling blocks are inputs from the exact source. All point,
trace, boundary, infinity, ruling and diagonal rows are polynomial in
these inputs. Their specialization is independent of the unknown
coefficient vector. -/
namespace Brent.Paper2.Nonlinear.OddJetCoefficient

open scoped BigOperators
abbrev M (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R

structure Sample (R : Type*) where
  K : Fin 2 → M R 16
  T : Fin 2 → M R 16
  Ts : Fin 2 → M R 16
  traceRows : Fin 2 → Fin 4 → M R 8
  qm : R
  c : R
  d : R

structure Data (R : Type*) where
  sampleAt : Nat → Sample R
  boundary : Fin 2 → R × R
  infinityC : R
  infinityD : R
  rulingL : Fin 2 → M R 4
  rulingR : Fin 2 → M R 4
  diagonalC : R
  diagonalD : R

variable {R S : Type*} [CommRing R] [CommRing S]

def mon (c d : R) (ch : Nat) (k : Fin 7) : R :=
  ![c,d,c*c,c*d,d*d,if ch=0 then c^3 else d^3,c*d*d] k

def pointRow (s : Sample R) (i : Fin 104) (j : Fin 448) : R :=
  let g : Fin 2 := Fin.ofNat 2 (j.val/224)
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  let e := Fin.ofNat 16 j.val
  let mo := mon s.c s.d ch k
  if i.val<96 then
    let gr := i.val/48
    let ty := i.val/16%3
    let t := Fin.ofNat 16 i.val
    if g.val≠gr then 0
    else if ty=0 then
      if ch=0 then if t=e then s.qm*mo else 0
      else -(s.K g t e*mo)
    else if ty=1 then
      if ch=0 then s.T g t e*mo else 0
    else if ch=1 then s.Ts g t e*mo else 0
  else
    let chart := (i.val-96)/4
    let power := Fin.ofNat 4 (i.val-96)
    if ch≠chart then 0
    else mo*s.traceRows (Fin.ofNat 2 chart) power
      (Fin.ofNat 8 (4*g.val+e.val/4)) (Fin.ofNat 8 (4*g.val+e.val%4))

def evalRow (c d : R) (i : Fin 64) (j : Fin 448) (leading : Bool) : R :=
  let g := j.val/224
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  if i.val/32=g ∧ i.val/16%2=ch ∧ i.val%16=j.val%16 then
    if leading && decide (k.val<5) then 0 else mon c d ch k
  else 0

def rulingRow (d : Data R) (i : Fin 32) (j : Fin 448) : R :=
  let g : Fin 2 := Fin.ofNat 2 (i.val/16)
  let ch := j.val/112%2
  let k := j.val/16%7
  let row := Fin.ofNat 4 (i.val/4)
  let col := Fin.ofNat 4 i.val
  let t := Fin.ofNat 4 (j.val/4)
  if g.val≠j.val/224 ∨ col≠Fin.ofNat 4 j.val then 0
  else if ch=0 ∧ k=5 then d.rulingL g row t
  else if ch=1 ∧ k=5 then -(d.rulingR g row t)
  else 0

def operator (d : Data R) : Matrix (Fin 1536) (Fin 448) R := fun i j =>
  if i.val<1248 then
    pointRow (d.sampleAt (i.val/104)) (Fin.ofNat 104 i.val) j
  else if i.val<1376 then
    let (c,e) := d.boundary (Fin.ofNat 2 ((i.val-1248)/64))
    evalRow c e (Fin.ofNat 64 (i.val-1248)) j false
  else if i.val<1440 then evalRow d.infinityC d.infinityD (Fin.ofNat 64 (i.val-1376)) j true
  else if i.val<1472 then rulingRow d (Fin.ofNat 32 (i.val-1440)) j
  else evalRow d.diagonalC d.diagonalD (Fin.ofNat 64 (i.val-1472)) j false

def mapSample (f : R →+* S) (s : Sample R) : Sample S :=
  ⟨fun g => (s.K g).map f,fun g => (s.T g).map f,
    fun g => (s.Ts g).map f,fun ch i => (s.traceRows ch i).map f,
    f s.qm,f s.c,f s.d⟩

def mapData (f : R →+* S) (d : Data R) : Data S :=
  ⟨fun i => mapSample f (d.sampleAt i),
    fun i => (f (d.boundary i).1,f (d.boundary i).2),
    f d.infinityC,f d.infinityD,
    fun g => (d.rulingL g).map f,fun g => (d.rulingR g).map f,
    f d.diagonalC,f d.diagonalD⟩

@[simp] theorem map_mon (f : R →+* S) (c d : R) (ch : Nat) (k : Fin 7) :
    f (mon c d ch k)=mon (f c) (f d) ch k := by
  fin_cases k <;> simp [mon,apply_ite (f : R → S)]

theorem map_pointRow (f : R →+* S) (s : Sample R) (i : Fin 104) (j : Fin 448) :
    f (pointRow s i j)=pointRow (mapSample f s) i j := by
  simp only [pointRow,mapSample,apply_ite (f : R → S),Matrix.map_apply,
    map_mul,map_neg,map_zero,map_mon]

theorem map_evalRow (f : R →+* S) (c d : R)
    (i : Fin 64) (j : Fin 448) (leading : Bool) :
    f (evalRow c d i j leading)=evalRow (f c) (f d) i j leading := by
  simp only [evalRow,apply_ite (f : R → S),map_zero,map_mon]

theorem map_rulingRow (f : R →+* S) (d : Data R) (i : Fin 32) (j : Fin 448) :
    f (rulingRow d i j)=rulingRow (mapData f d) i j := by
  simp only [rulingRow,mapData,apply_ite (f : R → S),Matrix.map_apply,
    map_neg,map_zero]

theorem operator_map (f : R →+* S) (d : Data R) :
    (operator d).map f=operator (mapData f d) := by
  ext i j
  change f (operator d i j)=operator (mapData f d) i j
  simp only [operator,apply_ite (f : R → S),map_pointRow,map_evalRow,
    map_rulingRow,mapData]

open CrossRuling (F)

def witnessSample (s : OddJet.Sample) : Sample F :=
  ⟨s.K,s.T,s.Ts,s.traceRows,s.qm,s.c,s.d⟩

def witness (o : Fin 2) : Data F :=
  let samples := Array.ofFn (OddJet.sample o)
  let a := (CrossRuling.leftRef o).r
  let b := (CrossRuling.rightRef o).r
  ⟨fun i => witnessSample (samples.getD i (OddJet.sample o 0)),
    OddJet.boundaryPoints o,OddJet.em o,-OddJet.el o,
    fun g row t => (1+CrossRuling.p*CrossRuling.ell o)*
      SmallDet.det4 (CrossRuling.block a g)*
      CrossRuling.block (a.transpose*CrossRuling.Om) g row t,
    fun g row t => (1+CrossRuling.p*CrossRuling.mu o)*
      SmallDet.det4 (CrossRuling.block b g)*
      CrossRuling.block (b.transpose*CrossRuling.Om) g row t,
    CrossRuling.ell o/CrossRuling.A,CrossRuling.mu o/CrossRuling.A⟩

/-- Equality with the complete existing first-jet operator, in
both root orders, including all unselected rows. -/
theorem witness_operator (o : Fin 2) :
    operator (witness o)=OddJet.operator o := by
  rfl

theorem kernel_zero {K : Type*} [Field K]
    (o : Fin 2) (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (d : Data R)
    (hd : mapData s d=witness o) (v : Fin 448 → K)
    (hv : (operator (mapData j d)).mulVec v=0) : v=0 := by
  apply OddJet.generic_kernel o s j hj (operator d) _ v
  · rw [operator_map,hd,witness_operator]
  · rwa [operator_map]

end Brent.Paper2.Nonlinear.OddJetCoefficient
