import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_264 : pack 3 (original 264) = packedSource 264 := by decide +kernel

theorem step_264 : checkStep 3 original boundedTrace 264 = true := by
  unfold checkStep
  rw [packed_264]
  decide +kernel

theorem packed_265 : pack 3 (original 265) = packedSource 265 := by decide +kernel

theorem step_265 : checkStep 3 original boundedTrace 265 = true := by
  unfold checkStep
  rw [packed_265]
  decide +kernel

theorem packed_266 : pack 3 (original 266) = packedSource 266 := by decide +kernel

theorem step_266 : checkStep 3 original boundedTrace 266 = true := by
  unfold checkStep
  rw [packed_266]
  decide +kernel

theorem packed_267 : pack 3 (original 267) = packedSource 267 := by decide +kernel

theorem step_267 : checkStep 3 original boundedTrace 267 = true := by
  unfold checkStep
  rw [packed_267]
  decide +kernel

theorem packed_268 : pack 3 (original 268) = packedSource 268 := by decide +kernel

theorem step_268 : checkStep 3 original boundedTrace 268 = true := by
  unfold checkStep
  rw [packed_268]
  decide +kernel

theorem packed_269 : pack 3 (original 269) = packedSource 269 := by decide +kernel

theorem step_269 : checkStep 3 original boundedTrace 269 = true := by
  unfold checkStep
  rw [packed_269]
  decide +kernel

theorem packed_270 : pack 3 (original 270) = packedSource 270 := by decide +kernel

theorem step_270 : checkStep 3 original boundedTrace 270 = true := by
  unfold checkStep
  rw [packed_270]
  decide +kernel

theorem packed_271 : pack 3 (original 271) = packedSource 271 := by decide +kernel

theorem step_271 : checkStep 3 original boundedTrace 271 = true := by
  unfold checkStep
  rw [packed_271]
  decide +kernel

theorem checkpoint_33 : runRows 3 512 sourceNat (List.range' 264 8) (state 264) = state 272 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
