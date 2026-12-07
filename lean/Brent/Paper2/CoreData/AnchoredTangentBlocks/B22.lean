import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_176 : pack 3 (original 176) = packedSource 176 := by decide +kernel

theorem step_176 : checkStep 3 original boundedTrace 176 = true := by
  unfold checkStep
  rw [packed_176]
  decide +kernel

theorem packed_177 : pack 3 (original 177) = packedSource 177 := by decide +kernel

theorem step_177 : checkStep 3 original boundedTrace 177 = true := by
  unfold checkStep
  rw [packed_177]
  decide +kernel

theorem packed_178 : pack 3 (original 178) = packedSource 178 := by decide +kernel

theorem step_178 : checkStep 3 original boundedTrace 178 = true := by
  unfold checkStep
  rw [packed_178]
  decide +kernel

theorem packed_179 : pack 3 (original 179) = packedSource 179 := by decide +kernel

theorem step_179 : checkStep 3 original boundedTrace 179 = true := by
  unfold checkStep
  rw [packed_179]
  decide +kernel

theorem packed_180 : pack 3 (original 180) = packedSource 180 := by decide +kernel

theorem step_180 : checkStep 3 original boundedTrace 180 = true := by
  unfold checkStep
  rw [packed_180]
  decide +kernel

theorem packed_181 : pack 3 (original 181) = packedSource 181 := by decide +kernel

theorem step_181 : checkStep 3 original boundedTrace 181 = true := by
  unfold checkStep
  rw [packed_181]
  decide +kernel

theorem packed_182 : pack 3 (original 182) = packedSource 182 := by decide +kernel

theorem step_182 : checkStep 3 original boundedTrace 182 = true := by
  unfold checkStep
  rw [packed_182]
  decide +kernel

theorem packed_183 : pack 3 (original 183) = packedSource 183 := by decide +kernel

theorem step_183 : checkStep 3 original boundedTrace 183 = true := by
  unfold checkStep
  rw [packed_183]
  decide +kernel

theorem checkpoint_22 : runRows 3 512 sourceNat (List.range' 176 8) (state 176) = state 184 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
