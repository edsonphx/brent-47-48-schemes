import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_248 : pack 3 (original 248) = packedSource 248 := by decide +kernel

theorem step_248 : checkStep 3 original boundedTrace 248 = true := by
  unfold checkStep
  rw [packed_248]
  decide +kernel

theorem packed_249 : pack 3 (original 249) = packedSource 249 := by decide +kernel

theorem step_249 : checkStep 3 original boundedTrace 249 = true := by
  unfold checkStep
  rw [packed_249]
  decide +kernel

theorem packed_250 : pack 3 (original 250) = packedSource 250 := by decide +kernel

theorem step_250 : checkStep 3 original boundedTrace 250 = true := by
  unfold checkStep
  rw [packed_250]
  decide +kernel

theorem packed_251 : pack 3 (original 251) = packedSource 251 := by decide +kernel

theorem step_251 : checkStep 3 original boundedTrace 251 = true := by
  unfold checkStep
  rw [packed_251]
  decide +kernel

theorem packed_252 : pack 3 (original 252) = packedSource 252 := by decide +kernel

theorem step_252 : checkStep 3 original boundedTrace 252 = true := by
  unfold checkStep
  rw [packed_252]
  decide +kernel

theorem packed_253 : pack 3 (original 253) = packedSource 253 := by decide +kernel

theorem step_253 : checkStep 3 original boundedTrace 253 = true := by
  unfold checkStep
  rw [packed_253]
  decide +kernel

theorem packed_254 : pack 3 (original 254) = packedSource 254 := by decide +kernel

theorem step_254 : checkStep 3 original boundedTrace 254 = true := by
  unfold checkStep
  rw [packed_254]
  decide +kernel

theorem packed_255 : pack 3 (original 255) = packedSource 255 := by decide +kernel

theorem step_255 : checkStep 3 original boundedTrace 255 = true := by
  unfold checkStep
  rw [packed_255]
  decide +kernel

theorem checkpoint_31 : runRows 3 512 sourceNat (List.range' 248 8) (state 248) = state 256 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
