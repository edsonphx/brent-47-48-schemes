import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_288 : pack 3 (original 288) = packedSource 288 := by decide +kernel

theorem step_288 : checkStep 3 original boundedTrace 288 = true := by
  unfold checkStep
  rw [packed_288]
  decide +kernel

theorem packed_289 : pack 3 (original 289) = packedSource 289 := by decide +kernel

theorem step_289 : checkStep 3 original boundedTrace 289 = true := by
  unfold checkStep
  rw [packed_289]
  decide +kernel

theorem packed_290 : pack 3 (original 290) = packedSource 290 := by decide +kernel

theorem step_290 : checkStep 3 original boundedTrace 290 = true := by
  unfold checkStep
  rw [packed_290]
  decide +kernel

theorem packed_291 : pack 3 (original 291) = packedSource 291 := by decide +kernel

theorem step_291 : checkStep 3 original boundedTrace 291 = true := by
  unfold checkStep
  rw [packed_291]
  decide +kernel

theorem packed_292 : pack 3 (original 292) = packedSource 292 := by decide +kernel

theorem step_292 : checkStep 3 original boundedTrace 292 = true := by
  unfold checkStep
  rw [packed_292]
  decide +kernel

theorem packed_293 : pack 3 (original 293) = packedSource 293 := by decide +kernel

theorem step_293 : checkStep 3 original boundedTrace 293 = true := by
  unfold checkStep
  rw [packed_293]
  decide +kernel

theorem packed_294 : pack 3 (original 294) = packedSource 294 := by decide +kernel

theorem step_294 : checkStep 3 original boundedTrace 294 = true := by
  unfold checkStep
  rw [packed_294]
  decide +kernel

theorem packed_295 : pack 3 (original 295) = packedSource 295 := by decide +kernel

theorem step_295 : checkStep 3 original boundedTrace 295 = true := by
  unfold checkStep
  rw [packed_295]
  decide +kernel

theorem checkpoint_36 : runRows 3 512 sourceNat (List.range' 288 8) (state 288) = state 296 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
