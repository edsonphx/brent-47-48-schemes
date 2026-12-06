import Brent.Paper2.Archive.Ambient.SourceInverse.Input

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_check_32 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (256+j.val)) = true := by
  decide +kernel

theorem source_check_33 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (264+j.val)) = true := by
  decide +kernel

theorem source_check_34 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (272+j.val)) = true := by
  decide +kernel

theorem source_check_35 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (280+j.val)) = true := by
  decide +kernel

theorem source_check_36 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (288+j.val)) = true := by
  decide +kernel

theorem source_check_37 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (296+j.val)) = true := by
  decide +kernel

theorem source_check_38 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (304+j.val)) = true := by
  decide +kernel

theorem source_check_39 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (312+j.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
