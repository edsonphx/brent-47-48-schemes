import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_8 : pack 3 (original 8) = packedSource 8 := by decide +kernel

theorem step_8 : checkStep 3 original boundedTrace 8 = true := by
  unfold checkStep
  rw [packed_8]
  decide +kernel

theorem packed_9 : pack 3 (original 9) = packedSource 9 := by decide +kernel

theorem step_9 : checkStep 3 original boundedTrace 9 = true := by
  unfold checkStep
  rw [packed_9]
  decide +kernel

theorem packed_10 : pack 3 (original 10) = packedSource 10 := by decide +kernel

theorem step_10 : checkStep 3 original boundedTrace 10 = true := by
  unfold checkStep
  rw [packed_10]
  decide +kernel

theorem packed_11 : pack 3 (original 11) = packedSource 11 := by decide +kernel

theorem step_11 : checkStep 3 original boundedTrace 11 = true := by
  unfold checkStep
  rw [packed_11]
  decide +kernel

theorem packed_12 : pack 3 (original 12) = packedSource 12 := by decide +kernel

theorem step_12 : checkStep 3 original boundedTrace 12 = true := by
  unfold checkStep
  rw [packed_12]
  decide +kernel

theorem packed_13 : pack 3 (original 13) = packedSource 13 := by decide +kernel

theorem step_13 : checkStep 3 original boundedTrace 13 = true := by
  unfold checkStep
  rw [packed_13]
  decide +kernel

theorem packed_14 : pack 3 (original 14) = packedSource 14 := by decide +kernel

theorem step_14 : checkStep 3 original boundedTrace 14 = true := by
  unfold checkStep
  rw [packed_14]
  decide +kernel

theorem packed_15 : pack 3 (original 15) = packedSource 15 := by decide +kernel

theorem step_15 : checkStep 3 original boundedTrace 15 = true := by
  unfold checkStep
  rw [packed_15]
  decide +kernel

theorem checkpoint_1 : runRows 3 512 sourceNat (List.range' 8 8) (state 8) = state 16 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
