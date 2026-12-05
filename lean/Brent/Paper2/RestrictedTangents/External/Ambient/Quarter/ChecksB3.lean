import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.CheckInput

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem check_block_18 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1152+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_19 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1216+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_20 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1280+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_21 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1344+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_22 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1408+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_23 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1472+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
