import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_224 : pack 3 (original 224) = packedSource 224 := by decide +kernel

theorem step_224 : checkStep 3 original boundedTrace 224 = true := by
  unfold checkStep
  rw [packed_224]
  decide +kernel

theorem packed_225 : pack 3 (original 225) = packedSource 225 := by decide +kernel

theorem step_225 : checkStep 3 original boundedTrace 225 = true := by
  unfold checkStep
  rw [packed_225]
  decide +kernel

theorem packed_226 : pack 3 (original 226) = packedSource 226 := by decide +kernel

theorem step_226 : checkStep 3 original boundedTrace 226 = true := by
  unfold checkStep
  rw [packed_226]
  decide +kernel

theorem packed_227 : pack 3 (original 227) = packedSource 227 := by decide +kernel

theorem step_227 : checkStep 3 original boundedTrace 227 = true := by
  unfold checkStep
  rw [packed_227]
  decide +kernel

theorem packed_228 : pack 3 (original 228) = packedSource 228 := by decide +kernel

theorem step_228 : checkStep 3 original boundedTrace 228 = true := by
  unfold checkStep
  rw [packed_228]
  decide +kernel

theorem packed_229 : pack 3 (original 229) = packedSource 229 := by decide +kernel

theorem step_229 : checkStep 3 original boundedTrace 229 = true := by
  unfold checkStep
  rw [packed_229]
  decide +kernel

theorem packed_230 : pack 3 (original 230) = packedSource 230 := by decide +kernel

theorem step_230 : checkStep 3 original boundedTrace 230 = true := by
  unfold checkStep
  rw [packed_230]
  decide +kernel

theorem packed_231 : pack 3 (original 231) = packedSource 231 := by decide +kernel

theorem step_231 : checkStep 3 original boundedTrace 231 = true := by
  unfold checkStep
  rw [packed_231]
  decide +kernel

theorem checkpoint_28 : runRows 3 512 sourceNat (List.range' 224 8) (state 224) = state 232 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
