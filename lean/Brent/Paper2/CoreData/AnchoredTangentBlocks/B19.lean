import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_152 : pack 3 (original 152) = packedSource 152 := by decide +kernel

theorem step_152 : checkStep 3 original boundedTrace 152 = true := by
  unfold checkStep
  rw [packed_152]
  decide +kernel

theorem packed_153 : pack 3 (original 153) = packedSource 153 := by decide +kernel

theorem step_153 : checkStep 3 original boundedTrace 153 = true := by
  unfold checkStep
  rw [packed_153]
  decide +kernel

theorem packed_154 : pack 3 (original 154) = packedSource 154 := by decide +kernel

theorem step_154 : checkStep 3 original boundedTrace 154 = true := by
  unfold checkStep
  rw [packed_154]
  decide +kernel

theorem packed_155 : pack 3 (original 155) = packedSource 155 := by decide +kernel

theorem step_155 : checkStep 3 original boundedTrace 155 = true := by
  unfold checkStep
  rw [packed_155]
  decide +kernel

theorem packed_156 : pack 3 (original 156) = packedSource 156 := by decide +kernel

theorem step_156 : checkStep 3 original boundedTrace 156 = true := by
  unfold checkStep
  rw [packed_156]
  decide +kernel

theorem packed_157 : pack 3 (original 157) = packedSource 157 := by decide +kernel

theorem step_157 : checkStep 3 original boundedTrace 157 = true := by
  unfold checkStep
  rw [packed_157]
  decide +kernel

theorem packed_158 : pack 3 (original 158) = packedSource 158 := by decide +kernel

theorem step_158 : checkStep 3 original boundedTrace 158 = true := by
  unfold checkStep
  rw [packed_158]
  decide +kernel

theorem packed_159 : pack 3 (original 159) = packedSource 159 := by decide +kernel

theorem step_159 : checkStep 3 original boundedTrace 159 = true := by
  unfold checkStep
  rw [packed_159]
  decide +kernel

theorem checkpoint_19 : runRows 3 512 sourceNat (List.range' 152 8) (state 152) = state 160 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
