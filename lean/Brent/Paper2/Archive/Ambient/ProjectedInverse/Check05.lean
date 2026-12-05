import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_80 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (640+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_81 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (648+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_82 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (656+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_83 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (664+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_84 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (672+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_85 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (680+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_86 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (688+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_87 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (696+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_88 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (704+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_89 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (712+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_90 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (720+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_91 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (728+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_92 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (736+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_93 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (744+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_94 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (752+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_95 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (760+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
