import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_56 : pack 3 (original 56) = packedSource 56 := by decide +kernel

theorem step_56 : checkStep 3 original boundedTrace 56 = true := by
  unfold checkStep
  rw [packed_56]
  decide +kernel

theorem packed_57 : pack 3 (original 57) = packedSource 57 := by decide +kernel

theorem step_57 : checkStep 3 original boundedTrace 57 = true := by
  unfold checkStep
  rw [packed_57]
  decide +kernel

theorem packed_58 : pack 3 (original 58) = packedSource 58 := by decide +kernel

theorem step_58 : checkStep 3 original boundedTrace 58 = true := by
  unfold checkStep
  rw [packed_58]
  decide +kernel

theorem packed_59 : pack 3 (original 59) = packedSource 59 := by decide +kernel

theorem step_59 : checkStep 3 original boundedTrace 59 = true := by
  unfold checkStep
  rw [packed_59]
  decide +kernel

theorem packed_60 : pack 3 (original 60) = packedSource 60 := by decide +kernel

theorem step_60 : checkStep 3 original boundedTrace 60 = true := by
  unfold checkStep
  rw [packed_60]
  decide +kernel

theorem packed_61 : pack 3 (original 61) = packedSource 61 := by decide +kernel

theorem step_61 : checkStep 3 original boundedTrace 61 = true := by
  unfold checkStep
  rw [packed_61]
  decide +kernel

theorem packed_62 : pack 3 (original 62) = packedSource 62 := by decide +kernel

theorem step_62 : checkStep 3 original boundedTrace 62 = true := by
  unfold checkStep
  rw [packed_62]
  decide +kernel

theorem packed_63 : pack 3 (original 63) = packedSource 63 := by decide +kernel

theorem step_63 : checkStep 3 original boundedTrace 63 = true := by
  unfold checkStep
  rw [packed_63]
  decide +kernel

theorem checkpoint_7 : runRows 3 512 sourceNat (List.range' 56 8) (state 56) = state 64 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
