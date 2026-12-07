import Brent.Paper2.RestrictedDimensions.Rank12.InverseData

/-! Bounded direct inverse checks, replacing the historical elimination replay. -/
namespace Brent.Paper2.RestrictedDimensions.Rank12
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_check_0 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (0+j.val)) = true := by
  decide +kernel

theorem inverse_check_1 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (8+j.val)) = true := by
  decide +kernel

theorem inverse_check_2 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (16+j.val)) = true := by
  decide +kernel

theorem inverse_check_3 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (24+j.val)) = true := by
  decide +kernel

theorem inverse_check_4 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (32+j.val)) = true := by
  decide +kernel

theorem inverse_check_5 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (40+j.val)) = true := by
  decide +kernel

theorem inverse_check_6 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (48+j.val)) = true := by
  decide +kernel

theorem inverse_check_7 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (56+j.val)) = true := by
  decide +kernel

theorem inverse_check_8 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (64+j.val)) = true := by
  decide +kernel

theorem inverse_check_9 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (72+j.val)) = true := by
  decide +kernel

theorem inverse_check_10 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (80+j.val)) = true := by
  decide +kernel

theorem inverse_check_11 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (88+j.val)) = true := by
  decide +kernel

theorem inverse_check_12 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (96+j.val)) = true := by
  decide +kernel

theorem inverse_check_13 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (104+j.val)) = true := by
  decide +kernel

theorem inverse_check_14 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (112+j.val)) = true := by
  decide +kernel

theorem inverse_check_15 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 2) inverseWitness
      (Fin.ofNat 551 (120+j.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank12
