import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_200 : pack 3 (original 200) = packedSource 200 := by decide +kernel

theorem step_200 : checkStep 3 original boundedTrace 200 = true := by
  unfold checkStep
  rw [packed_200]
  decide +kernel

theorem packed_201 : pack 3 (original 201) = packedSource 201 := by decide +kernel

theorem step_201 : checkStep 3 original boundedTrace 201 = true := by
  unfold checkStep
  rw [packed_201]
  decide +kernel

theorem packed_202 : pack 3 (original 202) = packedSource 202 := by decide +kernel

theorem step_202 : checkStep 3 original boundedTrace 202 = true := by
  unfold checkStep
  rw [packed_202]
  decide +kernel

theorem packed_203 : pack 3 (original 203) = packedSource 203 := by decide +kernel

theorem step_203 : checkStep 3 original boundedTrace 203 = true := by
  unfold checkStep
  rw [packed_203]
  decide +kernel

theorem packed_204 : pack 3 (original 204) = packedSource 204 := by decide +kernel

theorem step_204 : checkStep 3 original boundedTrace 204 = true := by
  unfold checkStep
  rw [packed_204]
  decide +kernel

theorem packed_205 : pack 3 (original 205) = packedSource 205 := by decide +kernel

theorem step_205 : checkStep 3 original boundedTrace 205 = true := by
  unfold checkStep
  rw [packed_205]
  decide +kernel

theorem packed_206 : pack 3 (original 206) = packedSource 206 := by decide +kernel

theorem step_206 : checkStep 3 original boundedTrace 206 = true := by
  unfold checkStep
  rw [packed_206]
  decide +kernel

theorem packed_207 : pack 3 (original 207) = packedSource 207 := by decide +kernel

theorem step_207 : checkStep 3 original boundedTrace 207 = true := by
  unfold checkStep
  rw [packed_207]
  decide +kernel

theorem checkpoint_25 : runRows 3 512 sourceNat (List.range' 200 8) (state 200) = state 208 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
