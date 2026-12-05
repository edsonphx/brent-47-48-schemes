import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_344 : pack 3 (original 344) = packedSource 344 := by decide +kernel

theorem step_344 : checkStep 3 original boundedTrace 344 = true := by
  unfold checkStep
  rw [packed_344]
  decide +kernel

theorem packed_345 : pack 3 (original 345) = packedSource 345 := by decide +kernel

theorem step_345 : checkStep 3 original boundedTrace 345 = true := by
  unfold checkStep
  rw [packed_345]
  decide +kernel

theorem packed_346 : pack 3 (original 346) = packedSource 346 := by decide +kernel

theorem step_346 : checkStep 3 original boundedTrace 346 = true := by
  unfold checkStep
  rw [packed_346]
  decide +kernel

theorem packed_347 : pack 3 (original 347) = packedSource 347 := by decide +kernel

theorem step_347 : checkStep 3 original boundedTrace 347 = true := by
  unfold checkStep
  rw [packed_347]
  decide +kernel

theorem packed_348 : pack 3 (original 348) = packedSource 348 := by decide +kernel

theorem step_348 : checkStep 3 original boundedTrace 348 = true := by
  unfold checkStep
  rw [packed_348]
  decide +kernel

theorem packed_349 : pack 3 (original 349) = packedSource 349 := by decide +kernel

theorem step_349 : checkStep 3 original boundedTrace 349 = true := by
  unfold checkStep
  rw [packed_349]
  decide +kernel

theorem packed_350 : pack 3 (original 350) = packedSource 350 := by decide +kernel

theorem step_350 : checkStep 3 original boundedTrace 350 = true := by
  unfold checkStep
  rw [packed_350]
  decide +kernel

theorem packed_351 : pack 3 (original 351) = packedSource 351 := by decide +kernel

theorem step_351 : checkStep 3 original boundedTrace 351 = true := by
  unfold checkStep
  rw [packed_351]
  decide +kernel

theorem checkpoint_43 : runRows 3 512 sourceNat (List.range' 344 8) (state 344) = state 352 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
