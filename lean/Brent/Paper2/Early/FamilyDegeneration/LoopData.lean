import Brent.Paper2.Early.FamilyDegeneration.Coefficient
import Brent.Paper2.Early.RationalFamilies.LwhData

/-! Actual cyclic loop polynomial table. The 49th word is the product
of the first two loops, not an independent formal matrix. -/
namespace Brent.Paper2.Early.FamilyDegeneration.Frames
open Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

def family := Brent.Paper2.Early.RationalFamilies.Lwh.family

def entry (k : Fin 16) : Entry :=
  (⟨k.val / 4, by omega⟩, ⟨k.val % 4, by omega⟩)

def index (a b : Fin 4) : Fin 16 := ⟨4*a.val+b.val, by omega⟩

theorem entry_index (a b : Fin 4) : entry (index a b) = (a,b) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem index_entry (k : Fin 16) : index (entry k).1 (entry k).2 = k := by
  fin_cases k <;> decide +kernel

def rawWord (m : Fin 3) (s : Fin 49) : PMat :=
  if h : s.val < 48 then loopNum family ⟨s.val,h⟩ m
  else pMul (loopNum family 0 m) (loopNum family 1 m)

def wordExponent (s : Fin 49) : ℕ := if s.val < 48 then 3 else 6

def word {K : Type*} [Field K] (t : K) (m : Fin 3) (s : Fin 49) :
    Matrix (Fin 4) (Fin 4) K :=
  if h : s.val < 48 then cycleLoop family t ⟨s.val,h⟩ m
  else cycleLoop family t 0 m * cycleLoop family t 1 m

theorem rawWord_eval {K : Type*} [Field K] (t : K) (m : Fin 3) (s : Fin 49)
    (hd : eval t family.den ≠ 0) :
    pEval t (rawWord m s) = (eval t family.den)^(wordExponent s) • word t m s := by
  unfold rawWord wordExponent word
  split_ifs with hs
  · exact loopNum_eval family t _ m hd
  · rw [pEval_mul, loopNum_eval family t 0 m hd, loopNum_eval family t 1 m hd]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    ring

private def row0_0 : Fin 16 → Coeffs := ![[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_1 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,-256],[],[]]
private def row0_2 : Fin 16 → Coeffs := ![[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_3 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_4 : Fin 16 → Coeffs := ![[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_5 : Fin 16 → Coeffs := ![[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_6 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[]]
private def row0_7 : Fin 16 → Coeffs := ![[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_8 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_9 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[]]
private def row0_10 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[]]
private def row0_11 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256],[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_12 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[]]
private def row0_13 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,-256],[],[]]
private def row0_14 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[],[0,0,0,256],[],[0,0,0,256],[0,0,0,-256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_15 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[]]
private def row0_16 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_17 : Fin 16 → Coeffs := ![[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_18 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[],[0,0,0,256],[],[0,0,0,-256],[0,0,0,-256],[],[0,0,0,256],[],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_19 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[]]
private def row0_20 : Fin 16 → Coeffs := ![[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_21 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256],[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_22 : Fin 16 → Coeffs := ![[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_23 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,-256],[],[]]
private def row0_24 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_25 : Fin 16 → Coeffs := ![[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_26 : Fin 16 → Coeffs := ![[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_27 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_28 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,256],[],[]]
private def row0_29 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[]]
private def row0_30 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[]]
private def row0_31 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[],[0,0,0,256],[],[0,0,0,-256],[0,0,0,-256],[],[0,0,0,256],[],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_32 : Fin 16 → Coeffs := ![[],[],[0,0,0,-256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_33 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_34 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_35 : Fin 16 → Coeffs := ![[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_36 : Fin 16 → Coeffs := ![[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_37 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,-256],[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_38 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[]]
private def row0_39 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_40 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[]]
private def row0_41 : Fin 16 → Coeffs := ![[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row0_42 : Fin 16 → Coeffs := ![[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,256],[],[0,0,0,-256],[],[0,0,0,-256],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_43 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,-256],[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,-256],[],[0,0,0,256]]
private def row0_44 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,256],[],[]]
private def row0_45 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,-256],[0,0,0,-256],[],[]]
private def row0_46 : Fin 16 → Coeffs := ![[],[],[0,0,0,-256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,-256],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row0_47 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[],[0,0,0,256],[],[0,0,0,256],[0,0,0,-256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256]]
private def row0_48 : Fin 16 → Coeffs := ![[0,0,0,0,0,0,131072],[0,0,0,0,0,0,-131072],[],[],[0,0,0,0,0,0,131072],[0,0,0,0,0,0,-131072],[],[],[0,0,0,0,0,0,-131072],[0,0,0,0,0,0,131072],[],[],[0,0,0,0,0,0,131072],[0,0,0,0,0,0,-131072],[],[]]
private def row1_0 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256]]
private def row1_1 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[0,0,0,-512],[],[],[],[],[],[],[],[],[],[],[]]
private def row1_2 : Fin 16 → Coeffs := ![[],[],[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[]]
private def row1_3 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[0,0,0,512]]
private def row1_4 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[],[],[],[],[],[],[],[]]
private def row1_5 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256]]
private def row1_6 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[0,0,0,-512],[],[],[],[],[],[],[],[0,0,0,512]]
private def row1_7 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[],[],[],[],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[],[],[],[]]
private def row1_8 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row1_9 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,-512],[],[],[],[],[],[],[]]
private def row1_10 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[],[],[],[],[0,0,0,-256],[0,0,0,-256],[0,0,0,-256],[0,0,0,256]]
private def row1_11 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[],[0,0,0,256],[],[0,0,0,256],[0,0,0,-256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256]]
private def row1_12 : Fin 16 → Coeffs := ![[],[],[0,0,0,-512],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[]]
private def row1_13 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[0,0,0,-512],[]]
private def row1_14 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[]]
private def row1_15 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,-256],[0,0,0,-256],[0,0,0,256],[0,0,0,-256],[],[],[],[]]
private def row1_16 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[]]
private def row1_17 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256]]
private def row1_18 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,-256],[],[],[0,0,0,256],[],[0,0,0,256],[0,0,0,-256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,256]]
private def row1_19 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,-256],[0,0,0,256],[0,0,0,-256],[0,0,0,-256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256]]
private def row1_20 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[0,0,0,512],[]]
private def row1_21 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,-256],[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,-256],[],[0,0,0,256]]
private def row1_22 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,512]]
private def row1_23 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,-256],[0,0,0,-256],[],[],[],[],[],[],[],[]]
private def row1_24 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row1_25 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256]]
private def row1_26 : Fin 16 → Coeffs := ![[],[0,0,0,512],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[]]
private def row1_27 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256]]
private def row1_28 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[0,0,0,-256],[0,0,0,-256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[],[],[],[],[],[],[],[]]
private def row1_29 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[0,0,0,-512],[],[],[],[0,0,0,512]]
private def row1_30 : Fin 16 → Coeffs := ![[],[0,0,0,-512],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[]]
private def row1_31 : Fin 16 → Coeffs := ![[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,256],[],[0,0,0,-256],[0,0,0,256],[],[0,0,0,256],[],[],[0,0,0,-256],[],[0,0,0,256]]
private def row1_32 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[],[],[],[],[],[],[],[]]
private def row1_33 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[0,0,0,512]]
private def row1_34 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,256],[],[],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[],[],[0,0,0,-256],[0,0,0,256]]
private def row1_35 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[],[],[],[],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[],[],[],[]]
private def row1_36 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,512],[],[]]
private def row1_37 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[0,0,0,512]]
private def row1_38 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,-512],[],[]]
private def row1_39 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[]]
private def row1_40 : Fin 16 → Coeffs := ![[0,0,0,256],[0,0,0,-256],[0,0,0,-256],[0,0,0,-256],[],[],[],[],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,256],[],[],[],[]]
private def row1_41 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[0,0,0,512]]
private def row1_42 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[]]
private def row1_43 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[],[],[],[]]
private def row1_44 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,-256],[0,0,0,-256],[0,0,0,256],[0,0,0,-256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,256]]
private def row1_45 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,256],[0,0,0,256],[0,0,0,256],[0,0,0,-256],[0,0,0,-256],[0,0,0,-256],[0,0,0,-256],[0,0,0,256]]
private def row1_46 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[],[]]
private def row1_47 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[],[],[0,0,0,512]]
private def row1_48 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,0,0,0,-262144],[],[],[],[0,0,0,0,0,0,-262144],[],[],[]]
private def row2_0 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[0,0,0,-512],[],[],[],[0,0,0,-512,2048],[],[],[],[0,0,0,512],[],[],[]]
private def row2_1 : Fin 16 → Coeffs := ![[],[0,0,128],[],[0,0,128],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[0,0,0,512]]
private def row2_2 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[],[],[],[0,0,0,0,-2048],[],[],[],[0,0,0,-512,2048],[],[]]
private def row2_3 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,512],[0,0,0,512],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[],[0,0,0,-512,2048],[0,0,0,-512],[0,0,0,-512],[]]
private def row2_4 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[0,0,0,512]]
private def row2_5 : Fin 16 → Coeffs := ![[],[0,0,0,-512],[],[0,0,0,-512],[],[0,0,0,512],[],[0,0,0,512],[],[0,0,0,0,-2048],[],[0,0,0,0,-2048],[],[],[],[]]
private def row2_6 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,-512],[],[]]
private def row2_7 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[0,0,0,0,-2048],[0,0,0,512,-2048],[],[0,0,0,512]]
private def row2_8 : Fin 16 → Coeffs := ![[],[0,0,0,-512],[],[],[],[0,0,0,512],[],[],[0,0,0,0,-2048],[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[],[0,0,0,-512],[],[]]
private def row2_9 : Fin 16 → Coeffs := ![[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[],[],[],[],[],[],[],[],[0,0,0,0,2048,-8192],[0,0,0,0,2048],[0,0,0,0,2048],[0,0,0,0,2048]]
private def row2_10 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[],[0,0,0,512],[],[0,0,0,512]]
private def row2_11 : Fin 16 → Coeffs := ![[0,0,0,0,2048],[0,0,0,-512],[0,0,0,-512],[0,0,0,-512],[0,0,0,0,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[0,0,0,0,0,8192],[],[0,0,0,512,-2048],[0,0,0,0,-2048],[],[0,0,0,0,-2048],[0,0,0,-512],[]]
private def row2_12 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,0,2048],[],[0,0,0,-512],[0,0,0,-512],[0,0,0,0,0,-8192],[],[0,0,0,0,2048],[0,0,0,0,2048],[0,0,0,0,-2048,8192],[],[0,0,0,512,-2048],[0,0,0,512,-2048]]
private def row2_13 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,512],[],[0,0,-128],[],[0,0,0,0,-2048],[],[0,0,0,512],[],[0,0,0,-512,2048],[],[0,0,128,-512],[]]
private def row2_14 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[0,0,0,512],[],[],[],[0,0,0,0,-2048],[],[],[0,0,0,0,2048],[0,0,0,-512,2048],[],[]]
private def row2_15 : Fin 16 → Coeffs := ![[0,0,0,0,2048],[0,0,0,-512,2048],[],[0,0,0,-512],[0,0,0,0,-2048],[0,0,0,512,-2048],[],[0,0,0,512],[0,0,0,0,0,8192],[0,0,0,0,-2048,8192],[],[0,0,0,0,-2048],[],[],[],[]]
private def row2_16 : Fin 16 → Coeffs := ![[0,0,0,512],[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,0,2048],[0,0,0,512],[],[0,0,0,0,2048],[],[0,0,0,-512],[]]
private def row2_17 : Fin 16 → Coeffs := ![[0,0,0,0,2048],[],[0,0,0,-512],[],[0,0,0,0,-2048],[],[0,0,0,512],[],[0,0,0,0,-2048,8192],[],[0,0,0,512,-2048],[],[0,0,0,0,2048],[],[0,0,0,-512],[]]
private def row2_18 : Fin 16 → Coeffs := ![[0,0,0,0,2048],[0,0,0,-512],[0,0,0,-512],[0,0,0,-512],[0,0,0,0,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[0,0,0,0,-2048,8192],[0,0,0,0,-2048],[0,0,0,512,-2048],[0,0,0,0,-2048],[0,0,0,0,2048],[],[0,0,0,-512],[]]
private def row2_19 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[],[],[],[],[]]
private def row2_20 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,128],[],[0,0,128],[],[0,0,0,-512],[],[0,0,0,-512],[],[0,0,-128,512],[],[0,0,-128,512]]
private def row2_21 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[0,0,0,0,2048],[0,0,0,512],[],[0,0,0,0,-2048],[0,0,0,512,-2048],[],[0,0,0,512]]
private def row2_22 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,0,2048],[],[0,0,0,-512],[0,0,0,-512],[],[],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[0,0,0,512]]
private def row2_23 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[0,0,0,512],[],[],[],[]]
private def row2_24 : Fin 16 → Coeffs := ![[],[0,0,0,-512],[],[],[],[0,0,0,512],[],[],[],[0,0,0,0,-2048],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[0,0,0,512]]
private def row2_25 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[],[],[],[]]
private def row2_26 : Fin 16 → Coeffs := ![[],[0,0,0,512],[0,0,128],[],[],[],[],[],[],[0,0,0,0,2048],[0,0,0,512],[],[],[],[],[]]
private def row2_27 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[0,0,0,-512],[],[],[],[],[0,0,0,512],[0,0,0,512],[0,0,0,512],[0,0,0,512],[],[],[]]
private def row2_28 : Fin 16 → Coeffs := ![[],[0,0,0,-512],[],[],[],[0,0,0,512],[],[],[],[0,0,0,512,-2048],[],[],[],[0,0,0,-512],[],[]]
private def row2_29 : Fin 16 → Coeffs := ![[],[],[],[],[],[0,0,0,512],[0,0,128],[],[],[],[],[],[],[0,0,0,-512],[0,0,-128],[]]
private def row2_30 : Fin 16 → Coeffs := ![[0,0,0,512],[0,0,-128,512],[],[0,0,-128],[],[],[],[],[0,0,0,0,2048],[0,0,0,-512,2048],[],[0,0,0,-512],[],[],[],[]]
private def row2_31 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[0,0,0,0,-2048],[],[0,0,0,512],[],[],[0,0,0,512],[],[0,0,0,512]]
private def row2_32 : Fin 16 → Coeffs := ![[],[0,0,0,-512],[],[],[],[0,0,0,512],[],[],[],[0,0,0,0,-2048],[],[],[],[],[],[]]
private def row2_33 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,512],[0,0,0,512],[],[],[],[0,0,0,-512],[],[0,0,0,-512],[0,0,0,-512],[],[],[0,0,0,512]]
private def row2_34 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[0,0,0,-512],[],[],[],[0,0,0,0,2048],[],[],[],[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512]]
private def row2_35 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[0,0,0,0,2048],[0,0,0,512],[],[],[],[],[]]
private def row2_36 : Fin 16 → Coeffs := ![[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[],[],[],[],[0,0,0,0,2048,-8192],[0,0,0,0,2048],[0,0,0,0,2048],[0,0,0,0,2048],[],[],[],[]]
private def row2_37 : Fin 16 → Coeffs := ![[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[0,0,0,0,2048],[],[0,0,0,-512],[0,0,0,-512],[0,0,0,0,2048,-8192],[0,0,0,0,2048],[0,0,0,0,2048],[0,0,0,0,2048],[0,0,0,0,-2048],[],[0,0,0,512],[0,0,0,512]]
private def row2_38 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[],[],[],[0,0,0,0,2048],[],[],[],[],[],[],[]]
private def row2_39 : Fin 16 → Coeffs := ![[0,0,0,512],[0,0,0,512],[],[],[],[],[],[],[0,0,0,0,2048],[0,0,0,-512,2048],[],[0,0,0,-512],[],[0,0,0,512],[],[0,0,0,512]]
private def row2_40 : Fin 16 → Coeffs := ![[],[0,0,0,0,-2048],[0,0,0,-512],[],[],[0,0,0,0,2048],[0,0,0,512],[],[],[0,0,0,0,2048,-8192],[0,0,0,512,-2048],[],[],[0,0,0,0,-2048],[0,0,0,-512],[]]
private def row2_41 : Fin 16 → Coeffs := ![[],[],[],[],[0,0,0,512],[0,0,-128,512],[],[0,0,-128],[],[],[],[],[0,0,0,-512],[0,0,128,-512],[],[0,0,128]]
private def row2_42 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[],[],[],[],[],[],[],[0,0,0,0,2048],[],[],[]]
private def row2_43 : Fin 16 → Coeffs := ![[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512],[0,0,0,0,2048],[],[0,0,0,-512],[0,0,0,-512],[0,0,0,0,0,-8192],[],[0,0,0,0,2048],[0,0,0,0,2048],[],[0,0,0,0,2048],[0,0,0,512],[0,0,0,512]]
private def row2_44 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[0,0,0,-512],[],[],[],[0,0,0,0,2048],[],[],[],[],[],[],[]]
private def row2_45 : Fin 16 → Coeffs := ![[],[],[],[],[],[],[],[],[],[],[],[],[0,0,0,512,-2048],[0,0,0,512],[0,0,0,512],[0,0,0,512]]
private def row2_46 : Fin 16 → Coeffs := ![[0,0,0,512],[],[0,0,-128],[],[],[],[],[],[],[],[],[],[0,0,0,0,2048],[],[0,0,0,-512],[]]
private def row2_47 : Fin 16 → Coeffs := ![[0,0,0,512],[],[],[],[],[0,0,0,512],[],[],[0,0,0,0,2048],[],[],[],[],[0,0,0,-512],[],[]]
private def row2_48 : Fin 16 → Coeffs := ![[],[0,0,0,0,0,65536],[],[0,0,0,0,0,65536],[],[0,0,0,0,0,-65536],[],[0,0,0,0,0,-65536],[],[0,0,0,0,0,-65536,262144],[],[0,0,0,0,0,-65536,262144],[],[0,0,0,0,0,65536],[],[0,0,0,0,0,65536]]
private def rows0 : Fin 49 → Fin 16 → Coeffs := ![row0_0,row0_1,row0_2,row0_3,row0_4,row0_5,row0_6,row0_7,row0_8,row0_9,row0_10,row0_11,row0_12,row0_13,row0_14,row0_15,row0_16,row0_17,row0_18,row0_19,row0_20,row0_21,row0_22,row0_23,row0_24,row0_25,row0_26,row0_27,row0_28,row0_29,row0_30,row0_31,row0_32,row0_33,row0_34,row0_35,row0_36,row0_37,row0_38,row0_39,row0_40,row0_41,row0_42,row0_43,row0_44,row0_45,row0_46,row0_47,row0_48]
private def rows1 : Fin 49 → Fin 16 → Coeffs := ![row1_0,row1_1,row1_2,row1_3,row1_4,row1_5,row1_6,row1_7,row1_8,row1_9,row1_10,row1_11,row1_12,row1_13,row1_14,row1_15,row1_16,row1_17,row1_18,row1_19,row1_20,row1_21,row1_22,row1_23,row1_24,row1_25,row1_26,row1_27,row1_28,row1_29,row1_30,row1_31,row1_32,row1_33,row1_34,row1_35,row1_36,row1_37,row1_38,row1_39,row1_40,row1_41,row1_42,row1_43,row1_44,row1_45,row1_46,row1_47,row1_48]
private def rows2 : Fin 49 → Fin 16 → Coeffs := ![row2_0,row2_1,row2_2,row2_3,row2_4,row2_5,row2_6,row2_7,row2_8,row2_9,row2_10,row2_11,row2_12,row2_13,row2_14,row2_15,row2_16,row2_17,row2_18,row2_19,row2_20,row2_21,row2_22,row2_23,row2_24,row2_25,row2_26,row2_27,row2_28,row2_29,row2_30,row2_31,row2_32,row2_33,row2_34,row2_35,row2_36,row2_37,row2_38,row2_39,row2_40,row2_41,row2_42,row2_43,row2_44,row2_45,row2_46,row2_47,row2_48]

def rawTable (m : Fin 3) (s : Fin 49) (k : Fin 16) : Coeffs :=
  ((![rows0,rows1,rows2] : Fin 3 → Fin 49 → Fin 16 → Coeffs) m) s k

def rawCheck (m : Fin 3) (s : Fin 49) (k : Fin 16) : Bool :=
  equalCheck (rawWord m s (entry k).1 (entry k).2) (rawTable m s k)

private theorem check0_0 (k : Fin 16) : rawCheck 0 0 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_1 (k : Fin 16) : rawCheck 0 1 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_2 (k : Fin 16) : rawCheck 0 2 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_3 (k : Fin 16) : rawCheck 0 3 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_4 (k : Fin 16) : rawCheck 0 4 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_5 (k : Fin 16) : rawCheck 0 5 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_6 (k : Fin 16) : rawCheck 0 6 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_7 (k : Fin 16) : rawCheck 0 7 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_8 (k : Fin 16) : rawCheck 0 8 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_9 (k : Fin 16) : rawCheck 0 9 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_10 (k : Fin 16) : rawCheck 0 10 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_11 (k : Fin 16) : rawCheck 0 11 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_12 (k : Fin 16) : rawCheck 0 12 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_13 (k : Fin 16) : rawCheck 0 13 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_14 (k : Fin 16) : rawCheck 0 14 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_15 (k : Fin 16) : rawCheck 0 15 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_16 (k : Fin 16) : rawCheck 0 16 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_17 (k : Fin 16) : rawCheck 0 17 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_18 (k : Fin 16) : rawCheck 0 18 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_19 (k : Fin 16) : rawCheck 0 19 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_20 (k : Fin 16) : rawCheck 0 20 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_21 (k : Fin 16) : rawCheck 0 21 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_22 (k : Fin 16) : rawCheck 0 22 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_23 (k : Fin 16) : rawCheck 0 23 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_24 (k : Fin 16) : rawCheck 0 24 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_25 (k : Fin 16) : rawCheck 0 25 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_26 (k : Fin 16) : rawCheck 0 26 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_27 (k : Fin 16) : rawCheck 0 27 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_28 (k : Fin 16) : rawCheck 0 28 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_29 (k : Fin 16) : rawCheck 0 29 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_30 (k : Fin 16) : rawCheck 0 30 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_31 (k : Fin 16) : rawCheck 0 31 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_32 (k : Fin 16) : rawCheck 0 32 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_33 (k : Fin 16) : rawCheck 0 33 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_34 (k : Fin 16) : rawCheck 0 34 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_35 (k : Fin 16) : rawCheck 0 35 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_36 (k : Fin 16) : rawCheck 0 36 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_37 (k : Fin 16) : rawCheck 0 37 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_38 (k : Fin 16) : rawCheck 0 38 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_39 (k : Fin 16) : rawCheck 0 39 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_40 (k : Fin 16) : rawCheck 0 40 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_41 (k : Fin 16) : rawCheck 0 41 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_42 (k : Fin 16) : rawCheck 0 42 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_43 (k : Fin 16) : rawCheck 0 43 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_44 (k : Fin 16) : rawCheck 0 44 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_45 (k : Fin 16) : rawCheck 0 45 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_46 (k : Fin 16) : rawCheck 0 46 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_47 (k : Fin 16) : rawCheck 0 47 k = true := by
  fin_cases k <;> decide +kernel
private theorem check0_48 (k : Fin 16) : rawCheck 0 48 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_0 (k : Fin 16) : rawCheck 1 0 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_1 (k : Fin 16) : rawCheck 1 1 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_2 (k : Fin 16) : rawCheck 1 2 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_3 (k : Fin 16) : rawCheck 1 3 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_4 (k : Fin 16) : rawCheck 1 4 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_5 (k : Fin 16) : rawCheck 1 5 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_6 (k : Fin 16) : rawCheck 1 6 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_7 (k : Fin 16) : rawCheck 1 7 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_8 (k : Fin 16) : rawCheck 1 8 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_9 (k : Fin 16) : rawCheck 1 9 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_10 (k : Fin 16) : rawCheck 1 10 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_11 (k : Fin 16) : rawCheck 1 11 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_12 (k : Fin 16) : rawCheck 1 12 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_13 (k : Fin 16) : rawCheck 1 13 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_14 (k : Fin 16) : rawCheck 1 14 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_15 (k : Fin 16) : rawCheck 1 15 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_16 (k : Fin 16) : rawCheck 1 16 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_17 (k : Fin 16) : rawCheck 1 17 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_18 (k : Fin 16) : rawCheck 1 18 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_19 (k : Fin 16) : rawCheck 1 19 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_20 (k : Fin 16) : rawCheck 1 20 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_21 (k : Fin 16) : rawCheck 1 21 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_22 (k : Fin 16) : rawCheck 1 22 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_23 (k : Fin 16) : rawCheck 1 23 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_24 (k : Fin 16) : rawCheck 1 24 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_25 (k : Fin 16) : rawCheck 1 25 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_26 (k : Fin 16) : rawCheck 1 26 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_27 (k : Fin 16) : rawCheck 1 27 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_28 (k : Fin 16) : rawCheck 1 28 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_29 (k : Fin 16) : rawCheck 1 29 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_30 (k : Fin 16) : rawCheck 1 30 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_31 (k : Fin 16) : rawCheck 1 31 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_32 (k : Fin 16) : rawCheck 1 32 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_33 (k : Fin 16) : rawCheck 1 33 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_34 (k : Fin 16) : rawCheck 1 34 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_35 (k : Fin 16) : rawCheck 1 35 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_36 (k : Fin 16) : rawCheck 1 36 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_37 (k : Fin 16) : rawCheck 1 37 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_38 (k : Fin 16) : rawCheck 1 38 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_39 (k : Fin 16) : rawCheck 1 39 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_40 (k : Fin 16) : rawCheck 1 40 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_41 (k : Fin 16) : rawCheck 1 41 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_42 (k : Fin 16) : rawCheck 1 42 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_43 (k : Fin 16) : rawCheck 1 43 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_44 (k : Fin 16) : rawCheck 1 44 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_45 (k : Fin 16) : rawCheck 1 45 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_46 (k : Fin 16) : rawCheck 1 46 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_47 (k : Fin 16) : rawCheck 1 47 k = true := by
  fin_cases k <;> decide +kernel
private theorem check1_48 (k : Fin 16) : rawCheck 1 48 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_0 (k : Fin 16) : rawCheck 2 0 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_1 (k : Fin 16) : rawCheck 2 1 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_2 (k : Fin 16) : rawCheck 2 2 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_3 (k : Fin 16) : rawCheck 2 3 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_4 (k : Fin 16) : rawCheck 2 4 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_5 (k : Fin 16) : rawCheck 2 5 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_6 (k : Fin 16) : rawCheck 2 6 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_7 (k : Fin 16) : rawCheck 2 7 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_8 (k : Fin 16) : rawCheck 2 8 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_9 (k : Fin 16) : rawCheck 2 9 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_10 (k : Fin 16) : rawCheck 2 10 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_11 (k : Fin 16) : rawCheck 2 11 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_12 (k : Fin 16) : rawCheck 2 12 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_13 (k : Fin 16) : rawCheck 2 13 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_14 (k : Fin 16) : rawCheck 2 14 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_15 (k : Fin 16) : rawCheck 2 15 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_16 (k : Fin 16) : rawCheck 2 16 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_17 (k : Fin 16) : rawCheck 2 17 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_18 (k : Fin 16) : rawCheck 2 18 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_19 (k : Fin 16) : rawCheck 2 19 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_20 (k : Fin 16) : rawCheck 2 20 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_21 (k : Fin 16) : rawCheck 2 21 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_22 (k : Fin 16) : rawCheck 2 22 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_23 (k : Fin 16) : rawCheck 2 23 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_24 (k : Fin 16) : rawCheck 2 24 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_25 (k : Fin 16) : rawCheck 2 25 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_26 (k : Fin 16) : rawCheck 2 26 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_27 (k : Fin 16) : rawCheck 2 27 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_28 (k : Fin 16) : rawCheck 2 28 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_29 (k : Fin 16) : rawCheck 2 29 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_30 (k : Fin 16) : rawCheck 2 30 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_31 (k : Fin 16) : rawCheck 2 31 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_32 (k : Fin 16) : rawCheck 2 32 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_33 (k : Fin 16) : rawCheck 2 33 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_34 (k : Fin 16) : rawCheck 2 34 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_35 (k : Fin 16) : rawCheck 2 35 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_36 (k : Fin 16) : rawCheck 2 36 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_37 (k : Fin 16) : rawCheck 2 37 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_38 (k : Fin 16) : rawCheck 2 38 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_39 (k : Fin 16) : rawCheck 2 39 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_40 (k : Fin 16) : rawCheck 2 40 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_41 (k : Fin 16) : rawCheck 2 41 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_42 (k : Fin 16) : rawCheck 2 42 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_43 (k : Fin 16) : rawCheck 2 43 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_44 (k : Fin 16) : rawCheck 2 44 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_45 (k : Fin 16) : rawCheck 2 45 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_46 (k : Fin 16) : rawCheck 2 46 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_47 (k : Fin 16) : rawCheck 2 47 k = true := by
  fin_cases k <;> decide +kernel
private theorem check2_48 (k : Fin 16) : rawCheck 2 48 k = true := by
  fin_cases k <;> decide +kernel

private theorem checks0 (s : Fin 49) (k : Fin 16) : rawCheck 0 s k = true := by
  revert k
  fin_cases s
  · exact check0_0
  · exact check0_1
  · exact check0_2
  · exact check0_3
  · exact check0_4
  · exact check0_5
  · exact check0_6
  · exact check0_7
  · exact check0_8
  · exact check0_9
  · exact check0_10
  · exact check0_11
  · exact check0_12
  · exact check0_13
  · exact check0_14
  · exact check0_15
  · exact check0_16
  · exact check0_17
  · exact check0_18
  · exact check0_19
  · exact check0_20
  · exact check0_21
  · exact check0_22
  · exact check0_23
  · exact check0_24
  · exact check0_25
  · exact check0_26
  · exact check0_27
  · exact check0_28
  · exact check0_29
  · exact check0_30
  · exact check0_31
  · exact check0_32
  · exact check0_33
  · exact check0_34
  · exact check0_35
  · exact check0_36
  · exact check0_37
  · exact check0_38
  · exact check0_39
  · exact check0_40
  · exact check0_41
  · exact check0_42
  · exact check0_43
  · exact check0_44
  · exact check0_45
  · exact check0_46
  · exact check0_47
  · exact check0_48

private theorem checks1 (s : Fin 49) (k : Fin 16) : rawCheck 1 s k = true := by
  revert k
  fin_cases s
  · exact check1_0
  · exact check1_1
  · exact check1_2
  · exact check1_3
  · exact check1_4
  · exact check1_5
  · exact check1_6
  · exact check1_7
  · exact check1_8
  · exact check1_9
  · exact check1_10
  · exact check1_11
  · exact check1_12
  · exact check1_13
  · exact check1_14
  · exact check1_15
  · exact check1_16
  · exact check1_17
  · exact check1_18
  · exact check1_19
  · exact check1_20
  · exact check1_21
  · exact check1_22
  · exact check1_23
  · exact check1_24
  · exact check1_25
  · exact check1_26
  · exact check1_27
  · exact check1_28
  · exact check1_29
  · exact check1_30
  · exact check1_31
  · exact check1_32
  · exact check1_33
  · exact check1_34
  · exact check1_35
  · exact check1_36
  · exact check1_37
  · exact check1_38
  · exact check1_39
  · exact check1_40
  · exact check1_41
  · exact check1_42
  · exact check1_43
  · exact check1_44
  · exact check1_45
  · exact check1_46
  · exact check1_47
  · exact check1_48

private theorem checks2 (s : Fin 49) (k : Fin 16) : rawCheck 2 s k = true := by
  revert k
  fin_cases s
  · exact check2_0
  · exact check2_1
  · exact check2_2
  · exact check2_3
  · exact check2_4
  · exact check2_5
  · exact check2_6
  · exact check2_7
  · exact check2_8
  · exact check2_9
  · exact check2_10
  · exact check2_11
  · exact check2_12
  · exact check2_13
  · exact check2_14
  · exact check2_15
  · exact check2_16
  · exact check2_17
  · exact check2_18
  · exact check2_19
  · exact check2_20
  · exact check2_21
  · exact check2_22
  · exact check2_23
  · exact check2_24
  · exact check2_25
  · exact check2_26
  · exact check2_27
  · exact check2_28
  · exact check2_29
  · exact check2_30
  · exact check2_31
  · exact check2_32
  · exact check2_33
  · exact check2_34
  · exact check2_35
  · exact check2_36
  · exact check2_37
  · exact check2_38
  · exact check2_39
  · exact check2_40
  · exact check2_41
  · exact check2_42
  · exact check2_43
  · exact check2_44
  · exact check2_45
  · exact check2_46
  · exact check2_47
  · exact check2_48

theorem rawChecks (m : Fin 3) (s : Fin 49) (k : Fin 16) : rawCheck m s k = true := by
  fin_cases m
  · exact checks0 s k
  · exact checks1 s k
  · exact checks2 s k

theorem rawTable_eval {K : Type*} [Field K] (t : K) (m : Fin 3) (s : Fin 49)
    (a b : Fin 4) (hd : eval t family.den ≠ 0) :
    eval t (rawTable m s (index a b)) =
      (eval t family.den)^(wordExponent s) * word t m s a b := by
  have h := equal_sound t _ _ (rawChecks m s (index a b))
  change eval t (rawWord m s (entry (index a b)).1 (entry (index a b)).2) =
    eval t (rawTable m s (index a b)) at h
  rw [entry_index] at h
  have e := congrArg (fun A : Matrix (Fin 4) (Fin 4) K => A a b) (rawWord_eval t m s hd)
  exact h.symm.trans (by simpa only [pEval, Matrix.smul_apply, smul_eq_mul] using e)

end Brent.Paper2.Early.FamilyDegeneration.Frames
