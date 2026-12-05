import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_80 : pack 3 (original 80) = packedSource 80 := by decide +kernel

theorem step_80 : checkStep 3 original boundedTrace 80 = true := by
  unfold checkStep
  rw [packed_80]
  decide +kernel

theorem packed_81 : pack 3 (original 81) = packedSource 81 := by decide +kernel

theorem step_81 : checkStep 3 original boundedTrace 81 = true := by
  unfold checkStep
  rw [packed_81]
  decide +kernel

theorem packed_82 : pack 3 (original 82) = packedSource 82 := by decide +kernel

theorem step_82 : checkStep 3 original boundedTrace 82 = true := by
  unfold checkStep
  rw [packed_82]
  decide +kernel

theorem packed_83 : pack 3 (original 83) = packedSource 83 := by decide +kernel

theorem step_83 : checkStep 3 original boundedTrace 83 = true := by
  unfold checkStep
  rw [packed_83]
  decide +kernel

theorem packed_84 : pack 3 (original 84) = packedSource 84 := by decide +kernel

theorem step_84 : checkStep 3 original boundedTrace 84 = true := by
  unfold checkStep
  rw [packed_84]
  decide +kernel

theorem packed_85 : pack 3 (original 85) = packedSource 85 := by decide +kernel

theorem step_85 : checkStep 3 original boundedTrace 85 = true := by
  unfold checkStep
  rw [packed_85]
  decide +kernel

theorem packed_86 : pack 3 (original 86) = packedSource 86 := by decide +kernel

theorem step_86 : checkStep 3 original boundedTrace 86 = true := by
  unfold checkStep
  rw [packed_86]
  decide +kernel

theorem packed_87 : pack 3 (original 87) = packedSource 87 := by decide +kernel

theorem step_87 : checkStep 3 original boundedTrace 87 = true := by
  unfold checkStep
  rw [packed_87]
  decide +kernel

theorem checkpoint_10 : runRows 3 512 sourceNat (List.range' 80 8) (state 80) = state 88 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
