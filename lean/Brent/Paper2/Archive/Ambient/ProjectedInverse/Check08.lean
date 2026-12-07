import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_128 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1024+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_129 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1032+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_130 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1040+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_131 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1048+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_132 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1056+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_133 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1064+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_134 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1072+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_135 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1080+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_136 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1088+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_137 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1096+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_138 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1104+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_139 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1112+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_140 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1120+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_141 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1128+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_142 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1136+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_143 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (1144+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
