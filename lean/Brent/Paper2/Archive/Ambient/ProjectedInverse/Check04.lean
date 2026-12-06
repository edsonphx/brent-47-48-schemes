import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_64 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (512+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_65 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (520+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_66 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (528+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_67 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (536+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_68 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (544+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_69 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (552+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_70 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (560+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_71 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (568+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_72 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (576+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_73 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (584+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_74 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (592+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_75 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (600+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_76 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (608+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_77 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (616+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_78 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (624+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_79 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (632+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
