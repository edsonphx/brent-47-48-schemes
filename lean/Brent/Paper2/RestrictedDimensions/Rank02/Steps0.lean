import Brent.Paper2.RestrictedDimensions.Rank02.Data

namespace Brent.Paper2.RestrictedDimensions.Rank02
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem step_0 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (0+k.val)) = true := by
  decide +kernel

theorem step_1 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (8+k.val)) = true := by
  decide +kernel

theorem step_2 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (16+k.val)) = true := by
  decide +kernel

theorem step_3 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (24+k.val)) = true := by
  decide +kernel

theorem step_4 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (32+k.val)) = true := by
  decide +kernel

theorem step_5 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (40+k.val)) = true := by
  decide +kernel

theorem step_6 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (48+k.val)) = true := by
  decide +kernel

theorem step_7 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (56+k.val)) = true := by
  decide +kernel

theorem step_8 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (64+k.val)) = true := by
  decide +kernel

theorem step_9 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (72+k.val)) = true := by
  decide +kernel

theorem step_10 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (80+k.val)) = true := by
  decide +kernel

theorem step_11 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (88+k.val)) = true := by
  decide +kernel

theorem step_12 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (96+k.val)) = true := by
  decide +kernel

theorem step_13 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (104+k.val)) = true := by
  decide +kernel

theorem step_14 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (112+k.val)) = true := by
  decide +kernel

theorem step_15 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 2) witness.trace (Fin.ofNat 551 (120+k.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank02
