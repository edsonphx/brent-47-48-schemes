import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_160 : pack 3 (original 160) = packedSource 160 := by decide +kernel

theorem step_160 : checkStep 3 original boundedTrace 160 = true := by
  unfold checkStep
  rw [packed_160]
  decide +kernel

theorem packed_161 : pack 3 (original 161) = packedSource 161 := by decide +kernel

theorem step_161 : checkStep 3 original boundedTrace 161 = true := by
  unfold checkStep
  rw [packed_161]
  decide +kernel

theorem packed_162 : pack 3 (original 162) = packedSource 162 := by decide +kernel

theorem step_162 : checkStep 3 original boundedTrace 162 = true := by
  unfold checkStep
  rw [packed_162]
  decide +kernel

theorem packed_163 : pack 3 (original 163) = packedSource 163 := by decide +kernel

theorem step_163 : checkStep 3 original boundedTrace 163 = true := by
  unfold checkStep
  rw [packed_163]
  decide +kernel

theorem packed_164 : pack 3 (original 164) = packedSource 164 := by decide +kernel

theorem step_164 : checkStep 3 original boundedTrace 164 = true := by
  unfold checkStep
  rw [packed_164]
  decide +kernel

theorem packed_165 : pack 3 (original 165) = packedSource 165 := by decide +kernel

theorem step_165 : checkStep 3 original boundedTrace 165 = true := by
  unfold checkStep
  rw [packed_165]
  decide +kernel

theorem packed_166 : pack 3 (original 166) = packedSource 166 := by decide +kernel

theorem step_166 : checkStep 3 original boundedTrace 166 = true := by
  unfold checkStep
  rw [packed_166]
  decide +kernel

theorem packed_167 : pack 3 (original 167) = packedSource 167 := by decide +kernel

theorem step_167 : checkStep 3 original boundedTrace 167 = true := by
  unfold checkStep
  rw [packed_167]
  decide +kernel

theorem checkpoint_20 : runRows 3 512 sourceNat (List.range' 160 8) (state 160) = state 168 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
