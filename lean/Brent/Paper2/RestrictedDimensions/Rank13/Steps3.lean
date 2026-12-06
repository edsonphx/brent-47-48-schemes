import Brent.Paper2.RestrictedDimensions.Rank13.InverseData

/-! Bounded direct inverse checks, replacing the historical elimination replay. -/
namespace Brent.Paper2.RestrictedDimensions.Rank13
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_check_48 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (384+j.val)) = true := by
  decide +kernel

theorem inverse_check_49 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (392+j.val)) = true := by
  decide +kernel

theorem inverse_check_50 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (400+j.val)) = true := by
  decide +kernel

theorem inverse_check_51 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (408+j.val)) = true := by
  decide +kernel

theorem inverse_check_52 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (416+j.val)) = true := by
  decide +kernel

theorem inverse_check_53 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (424+j.val)) = true := by
  decide +kernel

theorem inverse_check_54 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (432+j.val)) = true := by
  decide +kernel

theorem inverse_check_55 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (440+j.val)) = true := by
  decide +kernel

theorem inverse_check_56 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (448+j.val)) = true := by
  decide +kernel

theorem inverse_check_57 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (456+j.val)) = true := by
  decide +kernel

theorem inverse_check_58 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (464+j.val)) = true := by
  decide +kernel

theorem inverse_check_59 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (472+j.val)) = true := by
  decide +kernel

theorem inverse_check_60 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (480+j.val)) = true := by
  decide +kernel

theorem inverse_check_61 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (488+j.val)) = true := by
  decide +kernel

theorem inverse_check_62 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (496+j.val)) = true := by
  decide +kernel

theorem inverse_check_63 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 1 3) inverseWitness
      (Fin.ofNat 551 (504+j.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank13
