import Brent.Paper2.RestrictedDimensions.Rank13.InverseData

/-! Bounded direct inverse checks, replacing the historical elimination replay. -/
namespace Brent.Paper2.RestrictedDimensions.Rank13
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_check_16 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (128+j.val)) = true := by
  decide +kernel

theorem inverse_check_17 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (136+j.val)) = true := by
  decide +kernel

theorem inverse_check_18 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (144+j.val)) = true := by
  decide +kernel

theorem inverse_check_19 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (152+j.val)) = true := by
  decide +kernel

theorem inverse_check_20 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (160+j.val)) = true := by
  decide +kernel

theorem inverse_check_21 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (168+j.val)) = true := by
  decide +kernel

theorem inverse_check_22 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (176+j.val)) = true := by
  decide +kernel

theorem inverse_check_23 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (184+j.val)) = true := by
  decide +kernel

theorem inverse_check_24 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (192+j.val)) = true := by
  decide +kernel

theorem inverse_check_25 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (200+j.val)) = true := by
  decide +kernel

theorem inverse_check_26 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (208+j.val)) = true := by
  decide +kernel

theorem inverse_check_27 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (216+j.val)) = true := by
  decide +kernel

theorem inverse_check_28 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (224+j.val)) = true := by
  decide +kernel

theorem inverse_check_29 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (232+j.val)) = true := by
  decide +kernel

theorem inverse_check_30 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (240+j.val)) = true := by
  decide +kernel

theorem inverse_check_31 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (248+j.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank13
