import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.CheckInput

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem check_block_6 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (384+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_7 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (448+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_8 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (512+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_9 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (576+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_10 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (640+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_11 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (704+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
