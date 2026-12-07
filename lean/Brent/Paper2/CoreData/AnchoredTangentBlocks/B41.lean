import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_328 : pack 3 (original 328) = packedSource 328 := by decide +kernel

theorem step_328 : checkStep 3 original boundedTrace 328 = true := by
  unfold checkStep
  rw [packed_328]
  decide +kernel

theorem packed_329 : pack 3 (original 329) = packedSource 329 := by decide +kernel

theorem step_329 : checkStep 3 original boundedTrace 329 = true := by
  unfold checkStep
  rw [packed_329]
  decide +kernel

theorem packed_330 : pack 3 (original 330) = packedSource 330 := by decide +kernel

theorem step_330 : checkStep 3 original boundedTrace 330 = true := by
  unfold checkStep
  rw [packed_330]
  decide +kernel

theorem packed_331 : pack 3 (original 331) = packedSource 331 := by decide +kernel

theorem step_331 : checkStep 3 original boundedTrace 331 = true := by
  unfold checkStep
  rw [packed_331]
  decide +kernel

theorem packed_332 : pack 3 (original 332) = packedSource 332 := by decide +kernel

theorem step_332 : checkStep 3 original boundedTrace 332 = true := by
  unfold checkStep
  rw [packed_332]
  decide +kernel

theorem packed_333 : pack 3 (original 333) = packedSource 333 := by decide +kernel

theorem step_333 : checkStep 3 original boundedTrace 333 = true := by
  unfold checkStep
  rw [packed_333]
  decide +kernel

theorem packed_334 : pack 3 (original 334) = packedSource 334 := by decide +kernel

theorem step_334 : checkStep 3 original boundedTrace 334 = true := by
  unfold checkStep
  rw [packed_334]
  decide +kernel

theorem packed_335 : pack 3 (original 335) = packedSource 335 := by decide +kernel

theorem step_335 : checkStep 3 original boundedTrace 335 = true := by
  unfold checkStep
  rw [packed_335]
  decide +kernel

theorem checkpoint_41 : runRows 3 512 sourceNat (List.range' 328 8) (state 328) = state 336 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
