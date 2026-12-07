import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_112 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (896+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_113 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (904+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_114 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (912+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_115 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (920+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_116 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (928+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_117 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (936+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_118 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (944+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_119 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (952+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_120 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (960+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_121 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (968+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_122 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (976+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_123 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (984+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_124 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (992+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_125 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1000+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_126 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1008+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_127 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1016+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
