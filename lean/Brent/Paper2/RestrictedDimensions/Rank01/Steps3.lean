import Brent.Paper2.RestrictedDimensions.Rank01.Data

namespace Brent.Paper2.RestrictedDimensions.Rank01
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem step_48 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (384+k.val)) = true := by
  decide +kernel

theorem step_49 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (392+k.val)) = true := by
  decide +kernel

theorem step_50 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (400+k.val)) = true := by
  decide +kernel

theorem step_51 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (408+k.val)) = true := by
  decide +kernel

theorem step_52 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (416+k.val)) = true := by
  decide +kernel

theorem step_53 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (424+k.val)) = true := by
  decide +kernel

theorem step_54 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (432+k.val)) = true := by
  decide +kernel

theorem step_55 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (440+k.val)) = true := by
  decide +kernel

theorem step_56 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (448+k.val)) = true := by
  decide +kernel

theorem step_57 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (456+k.val)) = true := by
  decide +kernel

theorem step_58 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (464+k.val)) = true := by
  decide +kernel

theorem step_59 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (472+k.val)) = true := by
  decide +kernel

theorem step_60 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (480+k.val)) = true := by
  decide +kernel

theorem step_61 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (488+k.val)) = true := by
  decide +kernel

theorem step_62 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (496+k.val)) = true := by
  decide +kernel

theorem step_63 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 1) witness.trace (Fin.ofNat 551 (504+k.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank01
