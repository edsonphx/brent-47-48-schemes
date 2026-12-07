import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_232 : pack 3 (original 232) = packedSource 232 := by decide +kernel

theorem step_232 : checkStep 3 original boundedTrace 232 = true := by
  unfold checkStep
  rw [packed_232]
  decide +kernel

theorem packed_233 : pack 3 (original 233) = packedSource 233 := by decide +kernel

theorem step_233 : checkStep 3 original boundedTrace 233 = true := by
  unfold checkStep
  rw [packed_233]
  decide +kernel

theorem packed_234 : pack 3 (original 234) = packedSource 234 := by decide +kernel

theorem step_234 : checkStep 3 original boundedTrace 234 = true := by
  unfold checkStep
  rw [packed_234]
  decide +kernel

theorem packed_235 : pack 3 (original 235) = packedSource 235 := by decide +kernel

theorem step_235 : checkStep 3 original boundedTrace 235 = true := by
  unfold checkStep
  rw [packed_235]
  decide +kernel

theorem packed_236 : pack 3 (original 236) = packedSource 236 := by decide +kernel

theorem step_236 : checkStep 3 original boundedTrace 236 = true := by
  unfold checkStep
  rw [packed_236]
  decide +kernel

theorem packed_237 : pack 3 (original 237) = packedSource 237 := by decide +kernel

theorem step_237 : checkStep 3 original boundedTrace 237 = true := by
  unfold checkStep
  rw [packed_237]
  decide +kernel

theorem packed_238 : pack 3 (original 238) = packedSource 238 := by decide +kernel

theorem step_238 : checkStep 3 original boundedTrace 238 = true := by
  unfold checkStep
  rw [packed_238]
  decide +kernel

theorem packed_239 : pack 3 (original 239) = packedSource 239 := by decide +kernel

theorem step_239 : checkStep 3 original boundedTrace 239 = true := by
  unfold checkStep
  rw [packed_239]
  decide +kernel

theorem checkpoint_29 : runRows 3 512 sourceNat (List.range' 232 8) (state 232) = state 240 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
