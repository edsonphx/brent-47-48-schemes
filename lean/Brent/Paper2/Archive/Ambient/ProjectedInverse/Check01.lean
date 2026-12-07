import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_16 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (128+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_17 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (136+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_18 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (144+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_19 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (152+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_20 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (160+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_21 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (168+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_22 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (176+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_23 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (184+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_24 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (192+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_25 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (200+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_26 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (208+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_27 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (216+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_28 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (224+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_29 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (232+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_30 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (240+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_31 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (248+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
