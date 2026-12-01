import Brent.Paper2.Nonlinear.RankSpecialization

/-! The 160-column cross operator before specialization. Its entries are
ring expressions in the reference/sample data; no lifting of the
finite-field rank receipt is used. The specialization theorem below is
entrywise, including the common-ruling and diagonal rows.

The separate geometric obligation is to construct these data from the
generic physical source and prove their regularity at the rank witness. -/
namespace Brent.Paper2.Nonlinear.CrossCoefficient

open scoped BigOperators

structure Sample (R : Type*) where
  K : Matrix (Fin 16) (Fin 16) R
  P : Matrix (Fin 16) (Fin 16) R
  Q : Matrix (Fin 16) (Fin 16) R
  q : R
  c : R
  d : R

structure Data (R : Type*) where
  sample : Fin 20 → Sample R
  leftDet : R
  rightDet : R
  diagonalC : R
  diagonalD : R

variable {R S : Type*} [CommRing R] [CommRing S]

def mon (c d : R) (k : Fin 5) : R := ![c,d,c*c,c*d,d*d] k

def pointRow (s : Sample R) (i : Fin 48) (j : Fin 160) : R :=
  let ty := i.val/16
  let ch := j.val/80
  let k := Fin.ofNat 5 (j.val/16)
  let t := Fin.ofNat 16 i.val
  let e := Fin.ofNat 16 j.val
  let m := mon s.c s.d k
  if ty=0 then
    if ch=0 then if e=t then m*s.q else 0 else m*s.K t e
  else if ty=1 then
    if ch=0 then m*s.P t e else 0
  else if ch=1 then m*s.Q t e else 0

def rulingRow (d : Data R) (i : Fin 16) (j : Fin 160) : R :=
  if j.val=i.val then d.leftDet
  else if j.val=96+i.val then -d.rightDet else 0

def diagonalRow (d : Data R) (i : Fin 32) (j : Fin 160) : R :=
  if i.val/16=j.val/80 ∧ i.val%16=j.val%16 then
    mon d.diagonalC d.diagonalD (Fin.ofNat 5 (j.val/16))
  else 0

def operator (d : Data R) : Matrix (Fin 1008) (Fin 160) R := fun i j =>
  if i.val<960 then
    pointRow (d.sample (Fin.ofNat 20 (i.val/48))) (Fin.ofNat 48 i.val) j
  else if i.val<976 then rulingRow d (Fin.ofNat 16 (i.val-960)) j
  else diagonalRow d (Fin.ofNat 32 (i.val-976)) j

def mapSample (f : R →+* S) (s : Sample R) : Sample S :=
  ⟨s.K.map f,s.P.map f,s.Q.map f,f s.q,f s.c,f s.d⟩

def mapData (f : R →+* S) (d : Data R) : Data S :=
  ⟨fun i => mapSample f (d.sample i),f d.leftDet,f d.rightDet,
    f d.diagonalC,f d.diagonalD⟩

@[simp] theorem map_mon (f : R →+* S) (c d : R) (k : Fin 5) :
    f (mon c d k)=mon (f c) (f d) k := by
  fin_cases k <;> simp [mon]

theorem map_pointRow (f : R →+* S) (s : Sample R) (i : Fin 48) (j : Fin 160) :
    f (pointRow s i j)=pointRow (mapSample f s) i j := by
  simp [pointRow,mapSample,apply_ite,Matrix.map_apply]

theorem map_rulingRow (f : R →+* S) (d : Data R) (i : Fin 16) (j : Fin 160) :
    f (rulingRow d i j)=rulingRow (mapData f d) i j := by
  simp [rulingRow,mapData,apply_ite]

theorem map_diagonalRow (f : R →+* S) (d : Data R) (i : Fin 32) (j : Fin 160) :
    f (diagonalRow d i j)=diagonalRow (mapData f d) i j := by
  simp [diagonalRow,mapData,apply_ite]

theorem operator_map (f : R →+* S) (d : Data R) :
    (operator d).map f=operator (mapData f d) := by
  ext i j
  change f (operator d i j)=operator (mapData f d) i j
  simp [operator,apply_ite,map_pointRow,map_rulingRow,map_diagonalRow,mapData]

open CrossRuling (F)

def witness (o g : Fin 2) : Data F :=
  ⟨fun i =>
    let s := CrossRuling.sample o g i
    ⟨s.K,s.P,s.Q,s.q,s.c,s.d⟩,
    SmallDet.det4 (CrossRuling.block (CrossRuling.leftRef o).r g),
    SmallDet.det4 (CrossRuling.block (CrossRuling.rightRef o).r g),
    CrossRuling.ell o/CrossRuling.A,CrossRuling.mu o/CrossRuling.A⟩

/-- All 1008 rows, not only the selected minor, agree with the
existing executable rank certificate. -/
theorem witness_operator (o g : Fin 2) :
    operator (witness o g)=CrossRuling.operator o g := by
  rfl

/-- Generic coefficient injectivity, once the actual reference data
have been lifted and specialized entrywise. -/
theorem kernel_zero {K : Type*} [Field K]
    (o g : Fin 2) (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (d : Data R)
    (hd : mapData s d=witness o g) (v : Fin 160 → K)
    (hv : (operator (mapData j d)).mulVec v=0) : v=0 := by
  apply RankSpecialization.cross_kernel o g s j hj (operator d) _ v
  · rw [operator_map,hd,witness_operator]
  · rwa [operator_map]

end Brent.Paper2.Nonlinear.CrossCoefficient
