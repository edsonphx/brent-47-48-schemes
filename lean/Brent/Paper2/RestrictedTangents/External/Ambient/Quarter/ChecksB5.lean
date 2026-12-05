import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.CheckInput

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem check_block_30 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1920+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_31 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1984+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_32 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (2048+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_33 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (2112+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
