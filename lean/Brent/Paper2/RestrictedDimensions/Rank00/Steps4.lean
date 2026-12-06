import Brent.Paper2.RestrictedDimensions.Rank00.InverseData

/-! Bounded direct inverse checks, replacing the historical elimination replay. -/
namespace Brent.Paper2.RestrictedDimensions.Rank00
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem inverse_check_64 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 0) inverseWitness
      (Fin.ofNat 551 (512+j.val)) = true := by
  decide +kernel

theorem inverse_check_65 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 0) inverseWitness
      (Fin.ofNat 551 (520+j.val)) = true := by
  decide +kernel

theorem inverse_check_66 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 0) inverseWitness
      (Fin.ofNat 551 (528+j.val)) = true := by
  decide +kernel

theorem inverse_check_67 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 0) inverseWitness
      (Fin.ofNat 551 (536+j.val)) = true := by
  decide +kernel

theorem inverse_check_68 : ∀ j : Fin 8,
    RightInverse.checkRow 3 (witness.original 0 0) inverseWitness
      (Fin.ofNat 551 (544+j.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank00
