import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_304 : pack 3 (original 304) = packedSource 304 := by decide +kernel

theorem step_304 : checkStep 3 original boundedTrace 304 = true := by
  unfold checkStep
  rw [packed_304]
  decide +kernel

theorem packed_305 : pack 3 (original 305) = packedSource 305 := by decide +kernel

theorem step_305 : checkStep 3 original boundedTrace 305 = true := by
  unfold checkStep
  rw [packed_305]
  decide +kernel

theorem packed_306 : pack 3 (original 306) = packedSource 306 := by decide +kernel

theorem step_306 : checkStep 3 original boundedTrace 306 = true := by
  unfold checkStep
  rw [packed_306]
  decide +kernel

theorem packed_307 : pack 3 (original 307) = packedSource 307 := by decide +kernel

theorem step_307 : checkStep 3 original boundedTrace 307 = true := by
  unfold checkStep
  rw [packed_307]
  decide +kernel

theorem packed_308 : pack 3 (original 308) = packedSource 308 := by decide +kernel

theorem step_308 : checkStep 3 original boundedTrace 308 = true := by
  unfold checkStep
  rw [packed_308]
  decide +kernel

theorem packed_309 : pack 3 (original 309) = packedSource 309 := by decide +kernel

theorem step_309 : checkStep 3 original boundedTrace 309 = true := by
  unfold checkStep
  rw [packed_309]
  decide +kernel

theorem packed_310 : pack 3 (original 310) = packedSource 310 := by decide +kernel

theorem step_310 : checkStep 3 original boundedTrace 310 = true := by
  unfold checkStep
  rw [packed_310]
  decide +kernel

theorem packed_311 : pack 3 (original 311) = packedSource 311 := by decide +kernel

theorem step_311 : checkStep 3 original boundedTrace 311 = true := by
  unfold checkStep
  rw [packed_311]
  decide +kernel

theorem checkpoint_38 : runRows 3 512 sourceNat (List.range' 304 8) (state 304) = state 312 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
