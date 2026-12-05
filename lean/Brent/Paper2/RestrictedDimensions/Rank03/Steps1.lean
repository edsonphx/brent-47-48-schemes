import Brent.Paper2.RestrictedDimensions.Rank03.Data

namespace Brent.Paper2.RestrictedDimensions.Rank03
open Brent.PackedRank Brent.Paper2.RankWitness
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem step_16 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (128+k.val)) = true := by
  decide +kernel

theorem step_17 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (136+k.val)) = true := by
  decide +kernel

theorem step_18 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (144+k.val)) = true := by
  decide +kernel

theorem step_19 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (152+k.val)) = true := by
  decide +kernel

theorem step_20 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (160+k.val)) = true := by
  decide +kernel

theorem step_21 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (168+k.val)) = true := by
  decide +kernel

theorem step_22 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (176+k.val)) = true := by
  decide +kernel

theorem step_23 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (184+k.val)) = true := by
  decide +kernel

theorem step_24 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (192+k.val)) = true := by
  decide +kernel

theorem step_25 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (200+k.val)) = true := by
  decide +kernel

theorem step_26 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (208+k.val)) = true := by
  decide +kernel

theorem step_27 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (216+k.val)) = true := by
  decide +kernel

theorem step_28 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (224+k.val)) = true := by
  decide +kernel

theorem step_29 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (232+k.val)) = true := by
  decide +kernel

theorem step_30 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (240+k.val)) = true := by
  decide +kernel

theorem step_31 : ∀ k : Fin 8,
    checkStep 3 (witness.original 0 3) witness.trace (Fin.ofNat 551 (248+k.val)) = true := by
  decide +kernel

end Brent.Paper2.RestrictedDimensions.Rank03
