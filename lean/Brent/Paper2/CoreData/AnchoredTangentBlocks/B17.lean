import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_136 : pack 3 (original 136) = packedSource 136 := by decide +kernel

theorem step_136 : checkStep 3 original boundedTrace 136 = true := by
  unfold checkStep
  rw [packed_136]
  decide +kernel

theorem packed_137 : pack 3 (original 137) = packedSource 137 := by decide +kernel

theorem step_137 : checkStep 3 original boundedTrace 137 = true := by
  unfold checkStep
  rw [packed_137]
  decide +kernel

theorem packed_138 : pack 3 (original 138) = packedSource 138 := by decide +kernel

theorem step_138 : checkStep 3 original boundedTrace 138 = true := by
  unfold checkStep
  rw [packed_138]
  decide +kernel

theorem packed_139 : pack 3 (original 139) = packedSource 139 := by decide +kernel

theorem step_139 : checkStep 3 original boundedTrace 139 = true := by
  unfold checkStep
  rw [packed_139]
  decide +kernel

theorem packed_140 : pack 3 (original 140) = packedSource 140 := by decide +kernel

theorem step_140 : checkStep 3 original boundedTrace 140 = true := by
  unfold checkStep
  rw [packed_140]
  decide +kernel

theorem packed_141 : pack 3 (original 141) = packedSource 141 := by decide +kernel

theorem step_141 : checkStep 3 original boundedTrace 141 = true := by
  unfold checkStep
  rw [packed_141]
  decide +kernel

theorem packed_142 : pack 3 (original 142) = packedSource 142 := by decide +kernel

theorem step_142 : checkStep 3 original boundedTrace 142 = true := by
  unfold checkStep
  rw [packed_142]
  decide +kernel

theorem packed_143 : pack 3 (original 143) = packedSource 143 := by decide +kernel

theorem step_143 : checkStep 3 original boundedTrace 143 = true := by
  unfold checkStep
  rw [packed_143]
  decide +kernel

theorem checkpoint_17 : runRows 3 512 sourceNat (List.range' 136 8) (state 136) = state 144 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
