import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_96 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (768+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_97 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (776+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_98 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (784+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_99 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (792+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_100 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (800+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_101 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (808+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_102 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (816+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_103 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (824+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_104 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (832+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_105 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (840+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_106 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (848+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_107 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (856+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_108 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (864+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_109 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (872+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_110 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (880+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_111 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (888+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
