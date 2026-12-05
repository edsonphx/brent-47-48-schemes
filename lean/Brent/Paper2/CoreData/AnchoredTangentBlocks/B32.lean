import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_256 : pack 3 (original 256) = packedSource 256 := by decide +kernel

theorem step_256 : checkStep 3 original boundedTrace 256 = true := by
  unfold checkStep
  rw [packed_256]
  decide +kernel

theorem packed_257 : pack 3 (original 257) = packedSource 257 := by decide +kernel

theorem step_257 : checkStep 3 original boundedTrace 257 = true := by
  unfold checkStep
  rw [packed_257]
  decide +kernel

theorem packed_258 : pack 3 (original 258) = packedSource 258 := by decide +kernel

theorem step_258 : checkStep 3 original boundedTrace 258 = true := by
  unfold checkStep
  rw [packed_258]
  decide +kernel

theorem packed_259 : pack 3 (original 259) = packedSource 259 := by decide +kernel

theorem step_259 : checkStep 3 original boundedTrace 259 = true := by
  unfold checkStep
  rw [packed_259]
  decide +kernel

theorem packed_260 : pack 3 (original 260) = packedSource 260 := by decide +kernel

theorem step_260 : checkStep 3 original boundedTrace 260 = true := by
  unfold checkStep
  rw [packed_260]
  decide +kernel

theorem packed_261 : pack 3 (original 261) = packedSource 261 := by decide +kernel

theorem step_261 : checkStep 3 original boundedTrace 261 = true := by
  unfold checkStep
  rw [packed_261]
  decide +kernel

theorem packed_262 : pack 3 (original 262) = packedSource 262 := by decide +kernel

theorem step_262 : checkStep 3 original boundedTrace 262 = true := by
  unfold checkStep
  rw [packed_262]
  decide +kernel

theorem packed_263 : pack 3 (original 263) = packedSource 263 := by decide +kernel

theorem step_263 : checkStep 3 original boundedTrace 263 = true := by
  unfold checkStep
  rw [packed_263]
  decide +kernel

theorem checkpoint_32 : runRows 3 512 sourceNat (List.range' 256 8) (state 256) = state 264 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
