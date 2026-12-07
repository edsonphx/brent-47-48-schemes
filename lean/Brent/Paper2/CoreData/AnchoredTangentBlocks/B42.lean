import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_336 : pack 3 (original 336) = packedSource 336 := by decide +kernel

theorem step_336 : checkStep 3 original boundedTrace 336 = true := by
  unfold checkStep
  rw [packed_336]
  decide +kernel

theorem packed_337 : pack 3 (original 337) = packedSource 337 := by decide +kernel

theorem step_337 : checkStep 3 original boundedTrace 337 = true := by
  unfold checkStep
  rw [packed_337]
  decide +kernel

theorem packed_338 : pack 3 (original 338) = packedSource 338 := by decide +kernel

theorem step_338 : checkStep 3 original boundedTrace 338 = true := by
  unfold checkStep
  rw [packed_338]
  decide +kernel

theorem packed_339 : pack 3 (original 339) = packedSource 339 := by decide +kernel

theorem step_339 : checkStep 3 original boundedTrace 339 = true := by
  unfold checkStep
  rw [packed_339]
  decide +kernel

theorem packed_340 : pack 3 (original 340) = packedSource 340 := by decide +kernel

theorem step_340 : checkStep 3 original boundedTrace 340 = true := by
  unfold checkStep
  rw [packed_340]
  decide +kernel

theorem packed_341 : pack 3 (original 341) = packedSource 341 := by decide +kernel

theorem step_341 : checkStep 3 original boundedTrace 341 = true := by
  unfold checkStep
  rw [packed_341]
  decide +kernel

theorem packed_342 : pack 3 (original 342) = packedSource 342 := by decide +kernel

theorem step_342 : checkStep 3 original boundedTrace 342 = true := by
  unfold checkStep
  rw [packed_342]
  decide +kernel

theorem packed_343 : pack 3 (original 343) = packedSource 343 := by decide +kernel

theorem step_343 : checkStep 3 original boundedTrace 343 = true := by
  unfold checkStep
  rw [packed_343]
  decide +kernel

theorem checkpoint_42 : runRows 3 512 sourceNat (List.range' 336 8) (state 336) = state 344 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
