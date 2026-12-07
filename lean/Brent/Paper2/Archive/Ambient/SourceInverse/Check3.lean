import Brent.Paper2.Archive.Ambient.SourceInverse.Input

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_check_24 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (192+j.val)) = true := by
  decide +kernel

theorem source_check_25 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (200+j.val)) = true := by
  decide +kernel

theorem source_check_26 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (208+j.val)) = true := by
  decide +kernel

theorem source_check_27 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (216+j.val)) = true := by
  decide +kernel

theorem source_check_28 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (224+j.val)) = true := by
  decide +kernel

theorem source_check_29 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (232+j.val)) = true := by
  decide +kernel

theorem source_check_30 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (240+j.val)) = true := by
  decide +kernel

theorem source_check_31 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (248+j.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
