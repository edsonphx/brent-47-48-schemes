import Brent.Paper2.Nonlinear.OddJetCoefficient
import Brent.Paper2.Nonlinear.RankSpecialization

/-! The 1504-row, 448-column final odd--odd operator (mod 1013).
This is distinct from the 1536-row first-jet operator: its final
32 rows are the quadratic ruling identity, not the graph diagonal.
The full row layout is retained over the generic coefficient ring. -/
namespace Brent.Paper2.Nonlinear.OddRulingCoefficient

open scoped BigOperators
abbrev M (R : Type*) (n : Nat) := Matrix (Fin n) (Fin n) R

structure Sample (R : Type*) where
  K : Fin 2 → M R 16
  T : Fin 2 → M R 16
  Ts : Fin 2 → M R 16
  traceRows : Nat → Nat → M R 8
  qm : R
  c : R
  d : R

structure Data (R : Type*) where
  sample : Fin 12 → Sample R
  boundary : Fin 2 → R × R
  infinityC : R
  infinityD : R
  rulingL : Bool → Nat → M R 4
  rulingR : Bool → Nat → M R 4

variable {R S : Type*} [CommRing R] [CommRing S]

def pointRow (s : Sample R) (i : Fin 104) (j : Fin 448) : R :=
  let g : Fin 2 := Fin.ofNat 2 (j.val/224)
  let ch := j.val/112%2
  let k := Fin.ofNat 7 (j.val/16)
  let e := Fin.ofNat 16 j.val
  let mo := OddJetCoefficient.mon s.c s.d ch k
  if i.val<96 then
    let gr := i.val/48
    let ty := i.val/16%3
    let t := Fin.ofNat 16 i.val
    if g≠gr then 0
    else if ty=0 then
      if ch=0 then if t=e then s.qm*mo else 0
      else -(s.K g t e*mo)
    else if ty=1 then
      if ch=0 then s.T g t e*mo else 0
    else if ch=1 then s.Ts g t e*mo else 0
  else
    let chart := (i.val-96)/4
    let power := (i.val-96)%4
    if ch≠chart then 0
    else mo*s.traceRows chart power
      (Fin.ofNat 8 (4*g+e.val/4)) (Fin.ofNat 8 (4*g+e.val%4))

def rulingRow (d : Data R) (quadratic : Bool) (i : Fin 32) (j : Fin 448) : R :=
  let g := i.val/16
  let ch := j.val/112%2
  let k := j.val/16%7
  let row := Fin.ofNat 4 (i.val/4)
  let col := Fin.ofNat 4 i.val
  let t := Fin.ofNat 4 (j.val/4)
  if g≠j.val/224 ∨ col≠Fin.ofNat 4 j.val then 0
  else if ch=0 ∧ k=(if quadratic then 2 else 5) then d.rulingL quadratic g row t
  else if ch=1 ∧ k=(if quadratic then 4 else 5) then -(d.rulingR quadratic g row t)
  else 0

def operator (d : Data R) : Matrix (Fin 1504) (Fin 448) R := fun i j =>
  if i.val<1248 then
    pointRow (d.sample (Fin.ofNat 12 (i.val/104))) (Fin.ofNat 104 i.val) j
  else if i.val<1376 then
    let (c,e) := d.boundary (Fin.ofNat 2 ((i.val-1248)/64))
    OddJetCoefficient.evalRow c e (Fin.ofNat 64 (i.val-1248)) j false
  else if i.val<1440 then
    OddJetCoefficient.evalRow d.infinityC d.infinityD (Fin.ofNat 64 (i.val-1376)) j true
  else if i.val<1472 then rulingRow d false (Fin.ofNat 32 (i.val-1440)) j
  else rulingRow d true (Fin.ofNat 32 (i.val-1472)) j

def mapSample (f : R →+* S) (s : Sample R) : Sample S :=
  ⟨fun g => (s.K g).map f,fun g => (s.T g).map f,
    fun g => (s.Ts g).map f,fun ch i => (s.traceRows ch i).map f,
    f s.qm,f s.c,f s.d⟩

def mapData (f : R →+* S) (d : Data R) : Data S :=
  ⟨fun i => mapSample f (d.sample i),
    fun i => (f (d.boundary i).1,f (d.boundary i).2),
    f d.infinityC,f d.infinityD,
    fun q g => (d.rulingL q g).map f,fun q g => (d.rulingR q g).map f⟩

theorem map_pointRow (f : R →+* S) (s : Sample R) (i : Fin 104) (j : Fin 448) :
    f (pointRow s i j)=pointRow (mapSample f s) i j := by
  simp only [pointRow,mapSample,apply_ite (f : R → S),Matrix.map_apply,
    map_mul,map_neg,map_zero,OddJetCoefficient.map_mon]

theorem map_rulingRow (f : R →+* S) (d : Data R) (q : Bool)
    (i : Fin 32) (j : Fin 448) :
    f (rulingRow d q i j)=rulingRow (mapData f d) q i j := by
  simp only [rulingRow,mapData,apply_ite (f : R → S),Matrix.map_apply,
    map_neg,map_zero]

theorem operator_map (f : R →+* S) (d : Data R) :
    (operator d).map f=operator (mapData f d) := by
  ext i j
  change f (operator d i j)=operator (mapData f d) i j
  simp only [operator,apply_ite (f : R → S),map_pointRow,
    OddJetCoefficient.map_evalRow,map_rulingRow,mapData]

open OddRuling (F)

def witnessSample (s : OddRuling.Sample) : Sample F :=
  ⟨fun g => OddRuling.kron (OddRuling.block s.AA g) 1,
    fun g => OddRuling.comm (OddRuling.block s.AA g)*
      OddRuling.kron 1 (OddRuling.block s.J g).transpose,
    fun g => OddRuling.comm (OddRuling.block s.AS g)*
      OddRuling.kron 1 (OddRuling.block s.Js g).transpose,
    fun ch i => (if ch=0 then s.J*s.AA^i else s.Js*s.AS^i).transpose,
    s.qm,s.c,s.d⟩

def witness : Data F :=
  let a := OddRuling.leftRef.r
  let b := OddRuling.rightRef.r
  ⟨fun i => witnessSample (OddRuling.sample i),
    OddRuling.boundaryPoints,OddRuling.em,-OddRuling.el,
    fun q g row t => (if q then 1 else 1+OddRuling.p*OddRuling.ell)*
      SmallDet.det4 (OddRuling.block a g)*
      OddRuling.block (a.transpose*OddRuling.Om) g row t,
    fun q g row t => (if q then 1 else 1+OddRuling.p*OddRuling.mu)*
      SmallDet.det4 (OddRuling.block b g)*
      OddRuling.block (b.transpose*OddRuling.Om) g row t⟩

theorem mon_binding (c d : F) (ch : Nat) (k : Fin 7) :
    OddJetCoefficient.mon c d ch k=OddRuling.mon c d ch k := by
  fin_cases k <;> simp [OddJetCoefficient.mon,OddRuling.mon,pow_succ,pow_two]

theorem point_binding (s : OddRuling.Sample) (i : Fin 104) (j : Fin 448) :
    pointRow (witnessSample s) i j=OddRuling.pointRow s i j := by
  simp only [pointRow,OddRuling.pointRow,witnessSample,mon_binding]

theorem eval_binding (c d : F) (i : Fin 64) (j : Fin 448) (leading : Bool) :
    OddJetCoefficient.evalRow c d i j leading=OddRuling.evalRow c d i j leading := by
  simp only [OddJetCoefficient.evalRow,OddRuling.evalRow,mon_binding]

theorem witness_operator : operator witness=OddRuling.operator := by
  ext i j
  simp only [operator,OddRuling.operator,OddRuling.operatorEntry,witness,
    point_binding,eval_binding,rulingRow,OddRuling.rulingRow]

theorem kernel_zero {K : Type*} [Field K]
    (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (d : Data R)
    (hd : mapData s d=witness) (v : Fin 448 → K)
    (hv : (operator (mapData j d)).mulVec v=0) : v=0 := by
  apply RankSpecialization.odd_kernel s j hj (operator d) _ v
  · rw [operator_map,hd,witness_operator]
  · rwa [operator_map]

end Brent.Paper2.Nonlinear.OddRulingCoefficient
