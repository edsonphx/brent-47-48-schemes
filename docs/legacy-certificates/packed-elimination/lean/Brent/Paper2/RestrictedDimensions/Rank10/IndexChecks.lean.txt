import Brent.Paper2.RestrictedDimensions.Rank10.Data

namespace Brent.Paper2.RestrictedDimensions.Rank10
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem pivot_block_0 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (0+j.val)) = true := by
  decide +kernel

theorem pivot_block_1 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (64+j.val)) = true := by
  decide +kernel

theorem pivot_block_2 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (128+j.val)) = true := by
  decide +kernel

theorem pivot_block_3 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (192+j.val)) = true := by
  decide +kernel

theorem pivot_block_4 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (256+j.val)) = true := by
  decide +kernel

theorem pivot_block_5 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (320+j.val)) = true := by
  decide +kernel

theorem pivot_block_6 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (384+j.val)) = true := by
  decide +kernel

theorem pivot_block_7 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (448+j.val)) = true := by
  decide +kernel

theorem pivot_block_8 : ∀ j : Fin 64,
    checkPivot 3 witness.trace (Fin.ofNat 551 (512+j.val)) = true := by
  decide +kernel

theorem cover_block_0 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (0+j.val)) = true := by
  decide +kernel

theorem cover_block_1 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (64+j.val)) = true := by
  decide +kernel

theorem cover_block_2 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (128+j.val)) = true := by
  decide +kernel

theorem cover_block_3 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (192+j.val)) = true := by
  decide +kernel

theorem cover_block_4 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (256+j.val)) = true := by
  decide +kernel

theorem cover_block_5 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (320+j.val)) = true := by
  decide +kernel

theorem cover_block_6 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (384+j.val)) = true := by
  decide +kernel

theorem cover_block_7 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (448+j.val)) = true := by
  decide +kernel

theorem cover_block_8 : ∀ j : Fin 64,
    checkCover witness.trace (Fin.ofNat 551 (512+j.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank10
