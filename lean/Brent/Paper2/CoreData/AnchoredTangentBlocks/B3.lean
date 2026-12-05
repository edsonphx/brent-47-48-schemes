import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_24 : pack 3 (original 24) = packedSource 24 := by decide +kernel

theorem step_24 : checkStep 3 original boundedTrace 24 = true := by
  unfold checkStep
  rw [packed_24]
  decide +kernel

theorem packed_25 : pack 3 (original 25) = packedSource 25 := by decide +kernel

theorem step_25 : checkStep 3 original boundedTrace 25 = true := by
  unfold checkStep
  rw [packed_25]
  decide +kernel

theorem packed_26 : pack 3 (original 26) = packedSource 26 := by decide +kernel

theorem step_26 : checkStep 3 original boundedTrace 26 = true := by
  unfold checkStep
  rw [packed_26]
  decide +kernel

theorem packed_27 : pack 3 (original 27) = packedSource 27 := by decide +kernel

theorem step_27 : checkStep 3 original boundedTrace 27 = true := by
  unfold checkStep
  rw [packed_27]
  decide +kernel

theorem packed_28 : pack 3 (original 28) = packedSource 28 := by decide +kernel

theorem step_28 : checkStep 3 original boundedTrace 28 = true := by
  unfold checkStep
  rw [packed_28]
  decide +kernel

theorem packed_29 : pack 3 (original 29) = packedSource 29 := by decide +kernel

theorem step_29 : checkStep 3 original boundedTrace 29 = true := by
  unfold checkStep
  rw [packed_29]
  decide +kernel

theorem packed_30 : pack 3 (original 30) = packedSource 30 := by decide +kernel

theorem step_30 : checkStep 3 original boundedTrace 30 = true := by
  unfold checkStep
  rw [packed_30]
  decide +kernel

theorem packed_31 : pack 3 (original 31) = packedSource 31 := by decide +kernel

theorem step_31 : checkStep 3 original boundedTrace 31 = true := by
  unfold checkStep
  rw [packed_31]
  decide +kernel

theorem checkpoint_3 : runRows 3 512 sourceNat (List.range' 24 8) (state 24) = state 32 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
