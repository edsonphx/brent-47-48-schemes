import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_312 : pack 3 (original 312) = packedSource 312 := by decide +kernel

theorem step_312 : checkStep 3 original boundedTrace 312 = true := by
  unfold checkStep
  rw [packed_312]
  decide +kernel

theorem packed_313 : pack 3 (original 313) = packedSource 313 := by decide +kernel

theorem step_313 : checkStep 3 original boundedTrace 313 = true := by
  unfold checkStep
  rw [packed_313]
  decide +kernel

theorem packed_314 : pack 3 (original 314) = packedSource 314 := by decide +kernel

theorem step_314 : checkStep 3 original boundedTrace 314 = true := by
  unfold checkStep
  rw [packed_314]
  decide +kernel

theorem packed_315 : pack 3 (original 315) = packedSource 315 := by decide +kernel

theorem step_315 : checkStep 3 original boundedTrace 315 = true := by
  unfold checkStep
  rw [packed_315]
  decide +kernel

theorem packed_316 : pack 3 (original 316) = packedSource 316 := by decide +kernel

theorem step_316 : checkStep 3 original boundedTrace 316 = true := by
  unfold checkStep
  rw [packed_316]
  decide +kernel

theorem packed_317 : pack 3 (original 317) = packedSource 317 := by decide +kernel

theorem step_317 : checkStep 3 original boundedTrace 317 = true := by
  unfold checkStep
  rw [packed_317]
  decide +kernel

theorem packed_318 : pack 3 (original 318) = packedSource 318 := by decide +kernel

theorem step_318 : checkStep 3 original boundedTrace 318 = true := by
  unfold checkStep
  rw [packed_318]
  decide +kernel

theorem packed_319 : pack 3 (original 319) = packedSource 319 := by decide +kernel

theorem step_319 : checkStep 3 original boundedTrace 319 = true := by
  unfold checkStep
  rw [packed_319]
  decide +kernel

theorem checkpoint_39 : runRows 3 512 sourceNat (List.range' 312 8) (state 312) = state 320 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
