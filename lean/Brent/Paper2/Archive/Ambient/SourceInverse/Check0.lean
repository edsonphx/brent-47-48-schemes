import Brent.Paper2.Archive.Ambient.SourceInverse.Input

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_check_0 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (0+j.val)) = true := by
  decide +kernel

theorem source_check_1 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (8+j.val)) = true := by
  decide +kernel

theorem source_check_2 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (16+j.val)) = true := by
  decide +kernel

theorem source_check_3 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (24+j.val)) = true := by
  decide +kernel

theorem source_check_4 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (32+j.val)) = true := by
  decide +kernel

theorem source_check_5 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (40+j.val)) = true := by
  decide +kernel

theorem source_check_6 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (48+j.val)) = true := by
  decide +kernel

theorem source_check_7 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (56+j.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
