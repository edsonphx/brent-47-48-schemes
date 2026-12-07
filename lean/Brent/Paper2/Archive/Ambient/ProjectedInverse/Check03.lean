import Brent.Paper2.Archive.Ambient.ProjectedInverse.Input
import Brent.Paper2.Archive.Ambient.ProjectedInverse.Data

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem normal_inverse_check_48 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (384+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_49 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (392+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_50 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (400+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_51 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (408+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_52 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (416+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_53 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (424+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_54 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (432+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_55 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (440+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_56 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (448+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_57 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (456+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_58 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (464+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_59 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (472+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_60 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (480+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_61 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (488+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_62 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (496+i.val)) = true := by
  decide +kernel

theorem normal_inverse_check_63 : ∀ i : Fin 8,
    RightInverse.checkRow 3 normalMinorRow normalInverseWitness
      (Fin.ofNat 1805 (504+i.val)) = true := by
  decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
