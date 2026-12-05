import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.CheckInput

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem check_block_0 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (0+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_1 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (64+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_2 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (128+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_3 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (192+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_4 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (256+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_5 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (320+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
