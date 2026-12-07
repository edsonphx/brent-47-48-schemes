import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_32 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (256+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_33 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (264+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_34 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (272+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_35 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (280+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_36 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (288+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_37 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (296+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_38 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (304+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_39 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (312+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_40 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (320+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_41 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (328+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_42 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (336+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_43 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (344+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_44 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (352+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_45 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (360+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_46 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (368+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_47 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (376+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
