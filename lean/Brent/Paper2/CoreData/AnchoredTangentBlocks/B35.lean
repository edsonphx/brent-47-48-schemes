import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_280 : pack 3 (original 280) = packedSource 280 := by decide +kernel

theorem step_280 : checkStep 3 original boundedTrace 280 = true := by
  unfold checkStep
  rw [packed_280]
  decide +kernel

theorem packed_281 : pack 3 (original 281) = packedSource 281 := by decide +kernel

theorem step_281 : checkStep 3 original boundedTrace 281 = true := by
  unfold checkStep
  rw [packed_281]
  decide +kernel

theorem packed_282 : pack 3 (original 282) = packedSource 282 := by decide +kernel

theorem step_282 : checkStep 3 original boundedTrace 282 = true := by
  unfold checkStep
  rw [packed_282]
  decide +kernel

theorem packed_283 : pack 3 (original 283) = packedSource 283 := by decide +kernel

theorem step_283 : checkStep 3 original boundedTrace 283 = true := by
  unfold checkStep
  rw [packed_283]
  decide +kernel

theorem packed_284 : pack 3 (original 284) = packedSource 284 := by decide +kernel

theorem step_284 : checkStep 3 original boundedTrace 284 = true := by
  unfold checkStep
  rw [packed_284]
  decide +kernel

theorem packed_285 : pack 3 (original 285) = packedSource 285 := by decide +kernel

theorem step_285 : checkStep 3 original boundedTrace 285 = true := by
  unfold checkStep
  rw [packed_285]
  decide +kernel

theorem packed_286 : pack 3 (original 286) = packedSource 286 := by decide +kernel

theorem step_286 : checkStep 3 original boundedTrace 286 = true := by
  unfold checkStep
  rw [packed_286]
  decide +kernel

theorem packed_287 : pack 3 (original 287) = packedSource 287 := by decide +kernel

theorem step_287 : checkStep 3 original boundedTrace 287 = true := by
  unfold checkStep
  rw [packed_287]
  decide +kernel

theorem checkpoint_35 : runRows 3 512 sourceNat (List.range' 280 8) (state 280) = state 288 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
