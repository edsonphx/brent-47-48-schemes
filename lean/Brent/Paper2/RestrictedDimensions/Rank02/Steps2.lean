import Brent.Paper2.RestrictedDimensions.Rank02.InverseData

/-! Bounded direct inverse checks, replacing the historical elimination replay. -/
namespace Brent.Paper2.RestrictedDimensions.Rank02
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_check_32 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (256+j.val)) = true := by
  decide +kernel

theorem inverse_check_33 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (264+j.val)) = true := by
  decide +kernel

theorem inverse_check_34 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (272+j.val)) = true := by
  decide +kernel

theorem inverse_check_35 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (280+j.val)) = true := by
  decide +kernel

theorem inverse_check_36 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (288+j.val)) = true := by
  decide +kernel

theorem inverse_check_37 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (296+j.val)) = true := by
  decide +kernel

theorem inverse_check_38 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (304+j.val)) = true := by
  decide +kernel

theorem inverse_check_39 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (312+j.val)) = true := by
  decide +kernel

theorem inverse_check_40 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (320+j.val)) = true := by
  decide +kernel

theorem inverse_check_41 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (328+j.val)) = true := by
  decide +kernel

theorem inverse_check_42 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (336+j.val)) = true := by
  decide +kernel

theorem inverse_check_43 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (344+j.val)) = true := by
  decide +kernel

theorem inverse_check_44 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (352+j.val)) = true := by
  decide +kernel

theorem inverse_check_45 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (360+j.val)) = true := by
  decide +kernel

theorem inverse_check_46 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (368+j.val)) = true := by
  decide +kernel

theorem inverse_check_47 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 2) inverseWitness
      (Fin.ofNat 551 (376+j.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank02
