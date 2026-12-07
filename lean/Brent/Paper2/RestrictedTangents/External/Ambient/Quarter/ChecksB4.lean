import Brent.Paper2.RestrictedTangents.External.Ambient.Quarter.CheckInput

namespace Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
open Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem check_block_24 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1536+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_25 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1600+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_26 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1664+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_27 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1728+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_28 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1792+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

theorem check_block_29 : ∀ i : Fin 64,
    checkAt (Fin.ofNat 2153 (1856+i.val)) = true := by
  apply all_of_blocks8 _ 8 (by decide)
  intro k
  fin_cases k <;> decide +kernel

end Brent.Paper2.RestrictedTangents.External.Ambient.Quarter
