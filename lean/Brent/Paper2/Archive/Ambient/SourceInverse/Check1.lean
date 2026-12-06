import Brent.Paper2.Archive.Ambient.SourceInverse.Input

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_check_8 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (64+j.val)) = true := by
  decide +kernel

theorem source_check_9 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (72+j.val)) = true := by
  decide +kernel

theorem source_check_10 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (80+j.val)) = true := by
  decide +kernel

theorem source_check_11 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (88+j.val)) = true := by
  decide +kernel

theorem source_check_12 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (96+j.val)) = true := by
  decide +kernel

theorem source_check_13 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (104+j.val)) = true := by
  decide +kernel

theorem source_check_14 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (112+j.val)) = true := by
  decide +kernel

theorem source_check_15 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (120+j.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
