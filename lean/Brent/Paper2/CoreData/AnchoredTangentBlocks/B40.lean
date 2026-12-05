import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_320 : pack 3 (original 320) = packedSource 320 := by decide +kernel

theorem step_320 : checkStep 3 original boundedTrace 320 = true := by
  unfold checkStep
  rw [packed_320]
  decide +kernel

theorem packed_321 : pack 3 (original 321) = packedSource 321 := by decide +kernel

theorem step_321 : checkStep 3 original boundedTrace 321 = true := by
  unfold checkStep
  rw [packed_321]
  decide +kernel

theorem packed_322 : pack 3 (original 322) = packedSource 322 := by decide +kernel

theorem step_322 : checkStep 3 original boundedTrace 322 = true := by
  unfold checkStep
  rw [packed_322]
  decide +kernel

theorem packed_323 : pack 3 (original 323) = packedSource 323 := by decide +kernel

theorem step_323 : checkStep 3 original boundedTrace 323 = true := by
  unfold checkStep
  rw [packed_323]
  decide +kernel

theorem packed_324 : pack 3 (original 324) = packedSource 324 := by decide +kernel

theorem step_324 : checkStep 3 original boundedTrace 324 = true := by
  unfold checkStep
  rw [packed_324]
  decide +kernel

theorem packed_325 : pack 3 (original 325) = packedSource 325 := by decide +kernel

theorem step_325 : checkStep 3 original boundedTrace 325 = true := by
  unfold checkStep
  rw [packed_325]
  decide +kernel

theorem packed_326 : pack 3 (original 326) = packedSource 326 := by decide +kernel

theorem step_326 : checkStep 3 original boundedTrace 326 = true := by
  unfold checkStep
  rw [packed_326]
  decide +kernel

theorem packed_327 : pack 3 (original 327) = packedSource 327 := by decide +kernel

theorem step_327 : checkStep 3 original boundedTrace 327 = true := by
  unfold checkStep
  rw [packed_327]
  decide +kernel

theorem checkpoint_40 : runRows 3 512 sourceNat (List.range' 320 8) (state 320) = state 328 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
