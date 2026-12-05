import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_272 : pack 3 (original 272) = packedSource 272 := by decide +kernel

theorem step_272 : checkStep 3 original boundedTrace 272 = true := by
  unfold checkStep
  rw [packed_272]
  decide +kernel

theorem packed_273 : pack 3 (original 273) = packedSource 273 := by decide +kernel

theorem step_273 : checkStep 3 original boundedTrace 273 = true := by
  unfold checkStep
  rw [packed_273]
  decide +kernel

theorem packed_274 : pack 3 (original 274) = packedSource 274 := by decide +kernel

theorem step_274 : checkStep 3 original boundedTrace 274 = true := by
  unfold checkStep
  rw [packed_274]
  decide +kernel

theorem packed_275 : pack 3 (original 275) = packedSource 275 := by decide +kernel

theorem step_275 : checkStep 3 original boundedTrace 275 = true := by
  unfold checkStep
  rw [packed_275]
  decide +kernel

theorem packed_276 : pack 3 (original 276) = packedSource 276 := by decide +kernel

theorem step_276 : checkStep 3 original boundedTrace 276 = true := by
  unfold checkStep
  rw [packed_276]
  decide +kernel

theorem packed_277 : pack 3 (original 277) = packedSource 277 := by decide +kernel

theorem step_277 : checkStep 3 original boundedTrace 277 = true := by
  unfold checkStep
  rw [packed_277]
  decide +kernel

theorem packed_278 : pack 3 (original 278) = packedSource 278 := by decide +kernel

theorem step_278 : checkStep 3 original boundedTrace 278 = true := by
  unfold checkStep
  rw [packed_278]
  decide +kernel

theorem packed_279 : pack 3 (original 279) = packedSource 279 := by decide +kernel

theorem step_279 : checkStep 3 original boundedTrace 279 = true := by
  unfold checkStep
  rw [packed_279]
  decide +kernel

theorem checkpoint_34 : runRows 3 512 sourceNat (List.range' 272 8) (state 272) = state 280 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
