import Brent.Paper2.Nonlinear.CrossQuadraticEvaluation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Basic

/-! The original cross coefficient rows and their naturality over arbitrary
commutative rings. This module contains no archived rank verification. -/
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
  simp only [pointRow,mapSample,apply_ite (f : R → S),Matrix.map_apply,
    map_mul,map_zero,map_mon]

theorem map_rulingRow (f : R →+* S) (d : Data R) (i : Fin 16) (j : Fin 160) :
    f (rulingRow d i j)=rulingRow (mapData f d) i j := by
  simp only [rulingRow,mapData,apply_ite (f : R → S),map_neg,map_zero]

theorem map_diagonalRow (f : R →+* S) (d : Data R) (i : Fin 32) (j : Fin 160) :
    f (diagonalRow d i j)=diagonalRow (mapData f d) i j := by
  simp only [diagonalRow,mapData,apply_ite (f : R → S),map_mon,map_zero]

theorem operator_map (f : R →+* S) (d : Data R) :
    (operator d).map f=operator (mapData f d) := by
  ext i j
  change f (operator d i j)=operator (mapData f d) i j
  simp only [operator,apply_ite (f : R → S),map_pointRow,map_rulingRow,
    map_diagonalRow,mapData]

end Brent.Paper2.Nonlinear.CrossCoefficient
