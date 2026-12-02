import Brent.Paper2.CoreData.RelativeTangent0
import Brent.Paper2.CoreData.RelativeTangent1
import Brent.Paper2.CoreData.RelativeTangent2
import Brent.Paper2.CoreData.RelativeTangent3
import Brent.Paper2.Residual.InverseReplay
import Mathlib.Tactic
import Brent.Paper2.Residual.ModularMinor
import Brent.Census.Minors

namespace Brent.Paper2.ActualCore.RelativeTangent

def T : Matrix (Fin 352) (Fin 4) Rat := fun i j => ![v0,v1,v2,v3] j i

theorem kernel : J*T=0 := by
  ext e j
  fin_cases j
  · exact kernel0 e
  · exact kernel1 e
  · exact kernel2 e
  · exact kernel3 e

theorem pivot_entries : ∀ i j : Fin 4, T (freeCols i) j =
    (1 : Matrix (Fin 4) (Fin 4) Rat) i j := by decide

def P : Matrix (Fin 4) (Fin 352) Rat := fun i j => if j=freeCols i then 1 else 0

theorem left_inv : P*T=1 := by
  ext i j
  simpa [P,Matrix.mul_apply,Finset.sum_ite_eq'] using pivot_entries i j

theorem rank_T : T.rank=4 := by
  apply le_antisymm
  · simpa using Matrix.rank_le_card_width T
  · have h := Matrix.rank_mul_le_right P T
    rw [left_inv,Matrix.rank_one,Fintype.card_fin] at h
    exact h

def commonDen : Nat := 396571384502577175184093902841411257424537184622500000000

def minorZ : Matrix (Fin 348) (Fin 348) Int :=
  fun i j => ((commonDen : Rat)*minorQ i j).num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clear_entries : ∀ i j : Fin 348,
    (minorZ i j : Rat)=(commonDen : Rat)*minorQ i j := by decide +kernel

theorem clear_matrix : minorZ.map (Int.castRingHom Rat)=(commonDen : Rat) • minorQ :=
  Matrix.ext clear_entries

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

def minorF := minorZ.map (Int.castRingHom (ZMod 101))
def invF := Residual.InverseReplay.inverse minorF

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem inverse_entries : ∀ i j : Fin 348,
    (invF*minorF) i j=(1 : Matrix (Fin 348) (Fin 348) (ZMod 101)) i j := by decide +kernel

theorem rational_minor_nonzero : minorQ.det≠0 := by
  have hz := Residual.InverseReplay.det_nonzero minorF (Matrix.ext inverse_entries)
  have hq := Residual.ModularMinor.det_rat_ne_zero_of_int minorZ
    (Residual.ModularMinor.det_int_ne_zero_of_modular minorZ hz)
  rw [clear_matrix,Matrix.det_smul] at hq
  intro h
  exact hq (by rw [h,mul_zero])

theorem rank_J : J.rank=348 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero kernel
  rw [rank_T,Fintype.card_fin] at h
  have hl : 348≤J.rank := by
    by_contra hn
    exact rational_minor_nonzero (Census.Minors.det_submatrix_eq_zero J rows cols (by omega))
  omega

end Brent.Paper2.ActualCore.RelativeTangent
