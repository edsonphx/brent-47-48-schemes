import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_0 : pack 3 (original 0) = packedSource 0 := by decide +kernel

theorem step_0 : checkStep 3 original boundedTrace 0 = true := by
  unfold checkStep
  rw [packed_0]
  decide +kernel

theorem packed_1 : pack 3 (original 1) = packedSource 1 := by decide +kernel

theorem step_1 : checkStep 3 original boundedTrace 1 = true := by
  unfold checkStep
  rw [packed_1]
  decide +kernel

theorem packed_2 : pack 3 (original 2) = packedSource 2 := by decide +kernel

theorem step_2 : checkStep 3 original boundedTrace 2 = true := by
  unfold checkStep
  rw [packed_2]
  decide +kernel

theorem packed_3 : pack 3 (original 3) = packedSource 3 := by decide +kernel

theorem step_3 : checkStep 3 original boundedTrace 3 = true := by
  unfold checkStep
  rw [packed_3]
  decide +kernel

theorem packed_4 : pack 3 (original 4) = packedSource 4 := by decide +kernel

theorem step_4 : checkStep 3 original boundedTrace 4 = true := by
  unfold checkStep
  rw [packed_4]
  decide +kernel

theorem packed_5 : pack 3 (original 5) = packedSource 5 := by decide +kernel

theorem step_5 : checkStep 3 original boundedTrace 5 = true := by
  unfold checkStep
  rw [packed_5]
  decide +kernel

theorem packed_6 : pack 3 (original 6) = packedSource 6 := by decide +kernel

theorem step_6 : checkStep 3 original boundedTrace 6 = true := by
  unfold checkStep
  rw [packed_6]
  decide +kernel

theorem packed_7 : pack 3 (original 7) = packedSource 7 := by decide +kernel

theorem step_7 : checkStep 3 original boundedTrace 7 = true := by
  unfold checkStep
  rw [packed_7]
  decide +kernel

theorem checkpoint_0 : runRows 3 512 sourceNat (List.range' 0 8) (state 0) = state 8 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
