import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_240 : pack 3 (original 240) = packedSource 240 := by decide +kernel

theorem step_240 : checkStep 3 original boundedTrace 240 = true := by
  unfold checkStep
  rw [packed_240]
  decide +kernel

theorem packed_241 : pack 3 (original 241) = packedSource 241 := by decide +kernel

theorem step_241 : checkStep 3 original boundedTrace 241 = true := by
  unfold checkStep
  rw [packed_241]
  decide +kernel

theorem packed_242 : pack 3 (original 242) = packedSource 242 := by decide +kernel

theorem step_242 : checkStep 3 original boundedTrace 242 = true := by
  unfold checkStep
  rw [packed_242]
  decide +kernel

theorem packed_243 : pack 3 (original 243) = packedSource 243 := by decide +kernel

theorem step_243 : checkStep 3 original boundedTrace 243 = true := by
  unfold checkStep
  rw [packed_243]
  decide +kernel

theorem packed_244 : pack 3 (original 244) = packedSource 244 := by decide +kernel

theorem step_244 : checkStep 3 original boundedTrace 244 = true := by
  unfold checkStep
  rw [packed_244]
  decide +kernel

theorem packed_245 : pack 3 (original 245) = packedSource 245 := by decide +kernel

theorem step_245 : checkStep 3 original boundedTrace 245 = true := by
  unfold checkStep
  rw [packed_245]
  decide +kernel

theorem packed_246 : pack 3 (original 246) = packedSource 246 := by decide +kernel

theorem step_246 : checkStep 3 original boundedTrace 246 = true := by
  unfold checkStep
  rw [packed_246]
  decide +kernel

theorem packed_247 : pack 3 (original 247) = packedSource 247 := by decide +kernel

theorem step_247 : checkStep 3 original boundedTrace 247 = true := by
  unfold checkStep
  rw [packed_247]
  decide +kernel

theorem checkpoint_30 : runRows 3 512 sourceNat (List.range' 240 8) (state 240) = state 248 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
