import Brent.Paper2.RestrictedDimensions.Rank00.Data

namespace Brent.Paper2.RestrictedDimensions.Rank00
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem step_32 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (256+k.val)) = true := by
  decide +kernel

theorem step_33 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (264+k.val)) = true := by
  decide +kernel

theorem step_34 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (272+k.val)) = true := by
  decide +kernel

theorem step_35 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (280+k.val)) = true := by
  decide +kernel

theorem step_36 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (288+k.val)) = true := by
  decide +kernel

theorem step_37 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (296+k.val)) = true := by
  decide +kernel

theorem step_38 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (304+k.val)) = true := by
  decide +kernel

theorem step_39 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (312+k.val)) = true := by
  decide +kernel

theorem step_40 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (320+k.val)) = true := by
  decide +kernel

theorem step_41 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (328+k.val)) = true := by
  decide +kernel

theorem step_42 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (336+k.val)) = true := by
  decide +kernel

theorem step_43 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (344+k.val)) = true := by
  decide +kernel

theorem step_44 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (352+k.val)) = true := by
  decide +kernel

theorem step_45 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (360+k.val)) = true := by
  decide +kernel

theorem step_46 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (368+k.val)) = true := by
  decide +kernel

theorem step_47 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 0) witness.trace (Fin.ofNat 551 (376+k.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank00
