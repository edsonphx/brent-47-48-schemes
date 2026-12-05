import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_96 : pack 3 (original 96) = packedSource 96 := by decide +kernel

theorem step_96 : checkStep 3 original boundedTrace 96 = true := by
  unfold checkStep
  rw [packed_96]
  decide +kernel

theorem packed_97 : pack 3 (original 97) = packedSource 97 := by decide +kernel

theorem step_97 : checkStep 3 original boundedTrace 97 = true := by
  unfold checkStep
  rw [packed_97]
  decide +kernel

theorem packed_98 : pack 3 (original 98) = packedSource 98 := by decide +kernel

theorem step_98 : checkStep 3 original boundedTrace 98 = true := by
  unfold checkStep
  rw [packed_98]
  decide +kernel

theorem packed_99 : pack 3 (original 99) = packedSource 99 := by decide +kernel

theorem step_99 : checkStep 3 original boundedTrace 99 = true := by
  unfold checkStep
  rw [packed_99]
  decide +kernel

theorem packed_100 : pack 3 (original 100) = packedSource 100 := by decide +kernel

theorem step_100 : checkStep 3 original boundedTrace 100 = true := by
  unfold checkStep
  rw [packed_100]
  decide +kernel

theorem packed_101 : pack 3 (original 101) = packedSource 101 := by decide +kernel

theorem step_101 : checkStep 3 original boundedTrace 101 = true := by
  unfold checkStep
  rw [packed_101]
  decide +kernel

theorem packed_102 : pack 3 (original 102) = packedSource 102 := by decide +kernel

theorem step_102 : checkStep 3 original boundedTrace 102 = true := by
  unfold checkStep
  rw [packed_102]
  decide +kernel

theorem packed_103 : pack 3 (original 103) = packedSource 103 := by decide +kernel

theorem step_103 : checkStep 3 original boundedTrace 103 = true := by
  unfold checkStep
  rw [packed_103]
  decide +kernel

theorem checkpoint_12 : runRows 3 512 sourceNat (List.range' 96 8) (state 96) = state 104 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
