import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_120 : pack 3 (original 120) = packedSource 120 := by decide +kernel

theorem step_120 : checkStep 3 original boundedTrace 120 = true := by
  unfold checkStep
  rw [packed_120]
  decide +kernel

theorem packed_121 : pack 3 (original 121) = packedSource 121 := by decide +kernel

theorem step_121 : checkStep 3 original boundedTrace 121 = true := by
  unfold checkStep
  rw [packed_121]
  decide +kernel

theorem packed_122 : pack 3 (original 122) = packedSource 122 := by decide +kernel

theorem step_122 : checkStep 3 original boundedTrace 122 = true := by
  unfold checkStep
  rw [packed_122]
  decide +kernel

theorem packed_123 : pack 3 (original 123) = packedSource 123 := by decide +kernel

theorem step_123 : checkStep 3 original boundedTrace 123 = true := by
  unfold checkStep
  rw [packed_123]
  decide +kernel

theorem packed_124 : pack 3 (original 124) = packedSource 124 := by decide +kernel

theorem step_124 : checkStep 3 original boundedTrace 124 = true := by
  unfold checkStep
  rw [packed_124]
  decide +kernel

theorem packed_125 : pack 3 (original 125) = packedSource 125 := by decide +kernel

theorem step_125 : checkStep 3 original boundedTrace 125 = true := by
  unfold checkStep
  rw [packed_125]
  decide +kernel

theorem packed_126 : pack 3 (original 126) = packedSource 126 := by decide +kernel

theorem step_126 : checkStep 3 original boundedTrace 126 = true := by
  unfold checkStep
  rw [packed_126]
  decide +kernel

theorem packed_127 : pack 3 (original 127) = packedSource 127 := by decide +kernel

theorem step_127 : checkStep 3 original boundedTrace 127 = true := by
  unfold checkStep
  rw [packed_127]
  decide +kernel

theorem checkpoint_15 : runRows 3 512 sourceNat (List.range' 120 8) (state 120) = state 128 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
