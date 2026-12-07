import Brent.Paper2.RestrictedDimensions.Rank01.Data

namespace Brent.Paper2.RestrictedDimensions.Rank01
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem step_64 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (512+k.val)) = true := by
  decide +kernel

theorem step_65 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (520+k.val)) = true := by
  decide +kernel

theorem step_66 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (528+k.val)) = true := by
  decide +kernel

theorem step_67 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (536+k.val)) = true := by
  decide +kernel

theorem step_68 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (544+k.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank01
