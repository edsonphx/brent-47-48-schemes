import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_40 : pack 3 (original 40) = packedSource 40 := by decide +kernel

theorem step_40 : checkStep 3 original boundedTrace 40 = true := by
  unfold checkStep
  rw [packed_40]
  decide +kernel

theorem packed_41 : pack 3 (original 41) = packedSource 41 := by decide +kernel

theorem step_41 : checkStep 3 original boundedTrace 41 = true := by
  unfold checkStep
  rw [packed_41]
  decide +kernel

theorem packed_42 : pack 3 (original 42) = packedSource 42 := by decide +kernel

theorem step_42 : checkStep 3 original boundedTrace 42 = true := by
  unfold checkStep
  rw [packed_42]
  decide +kernel

theorem packed_43 : pack 3 (original 43) = packedSource 43 := by decide +kernel

theorem step_43 : checkStep 3 original boundedTrace 43 = true := by
  unfold checkStep
  rw [packed_43]
  decide +kernel

theorem packed_44 : pack 3 (original 44) = packedSource 44 := by decide +kernel

theorem step_44 : checkStep 3 original boundedTrace 44 = true := by
  unfold checkStep
  rw [packed_44]
  decide +kernel

theorem packed_45 : pack 3 (original 45) = packedSource 45 := by decide +kernel

theorem step_45 : checkStep 3 original boundedTrace 45 = true := by
  unfold checkStep
  rw [packed_45]
  decide +kernel

theorem packed_46 : pack 3 (original 46) = packedSource 46 := by decide +kernel

theorem step_46 : checkStep 3 original boundedTrace 46 = true := by
  unfold checkStep
  rw [packed_46]
  decide +kernel

theorem packed_47 : pack 3 (original 47) = packedSource 47 := by decide +kernel

theorem step_47 : checkStep 3 original boundedTrace 47 = true := by
  unfold checkStep
  rw [packed_47]
  decide +kernel

theorem checkpoint_5 : runRows 3 512 sourceNat (List.range' 40 8) (state 40) = state 48 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
