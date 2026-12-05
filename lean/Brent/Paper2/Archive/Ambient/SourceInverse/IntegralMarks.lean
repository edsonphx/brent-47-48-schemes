import Brent.Paper2.Archive.Ambient.Differential

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_sparse_integral (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    (sparseMark s m i).den = 1 := by
  rw [sparseMark_replay]
  revert m i
  fin_cases s <;> decide +kernel

theorem source_embedding_integral (m : Fin 3) (i : Fin 16) (k : Fin 8) :
    (vMark m i k).den = 1 := by
  revert k
  fin_cases m <;> fin_cases i <;> decide +kernel

private theorem neg_integral (x : Rat) (h : x.den = 1) : (-x).den = 1 := by
  rw [← Rat.coe_int_num_of_den_eq_one h]
  simp

theorem source_sym_integral (j : Fin 141) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    (symDerivative j s m i).den = 1 := by
  unfold symDerivative factorAt
  dsimp only
  split_ifs <;> first | rfl | exact source_sparse_integral _ _ _ | exact neg_integral _ (source_sparse_integral _ _ _)

theorem source_core_integral (j : Fin 352) (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    (coreDerivative j s m i).den = 1 := by
  unfold coreDerivative
  generalize freeSlot j = x
  rcases x with ⟨q,n,k⟩
  dsimp only
  split_ifs <;> first | rfl | exact source_embedding_integral _ _ _

end Brent.Paper2.Archive.AmbientChart.Differential
