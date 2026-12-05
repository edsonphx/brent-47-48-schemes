import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_0 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (0+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_1 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (8+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_2 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (16+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_3 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (24+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_4 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (32+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_5 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (40+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_6 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (48+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_7 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (56+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_8 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (64+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_9 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (72+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_10 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (80+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_11 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (88+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_12 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (96+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_13 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (104+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_14 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (112+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_15 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (120+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
