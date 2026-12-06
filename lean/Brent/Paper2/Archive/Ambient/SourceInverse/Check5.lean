import Brent.Paper2.Archive.Ambient.SourceInverse.Input

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_check_40 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (320+j.val)) = true := by
  decide +kernel

theorem source_check_41 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (328+j.val)) = true := by
  decide +kernel

theorem source_check_42 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (336+j.val)) = true := by
  decide +kernel

theorem source_check_43 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (344+j.val)) = true := by
  decide +kernel

theorem source_check_44 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (352+j.val)) = true := by
  decide +kernel

theorem source_check_45 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (360+j.val)) = true := by
  decide +kernel

theorem source_check_46 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (368+j.val)) = true := by
  decide +kernel

theorem source_check_47 : ∀ j : Fin 8,
    RightInverse.checkRow 3 sourceMinorRow sourceInverseWitness (Fin.ofNat 499 (376+j.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
