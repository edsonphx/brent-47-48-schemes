import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_216 : pack 3 (original 216) = packedSource 216 := by decide +kernel

theorem step_216 : checkStep 3 original boundedTrace 216 = true := by
  unfold checkStep
  rw [packed_216]
  decide +kernel

theorem packed_217 : pack 3 (original 217) = packedSource 217 := by decide +kernel

theorem step_217 : checkStep 3 original boundedTrace 217 = true := by
  unfold checkStep
  rw [packed_217]
  decide +kernel

theorem packed_218 : pack 3 (original 218) = packedSource 218 := by decide +kernel

theorem step_218 : checkStep 3 original boundedTrace 218 = true := by
  unfold checkStep
  rw [packed_218]
  decide +kernel

theorem packed_219 : pack 3 (original 219) = packedSource 219 := by decide +kernel

theorem step_219 : checkStep 3 original boundedTrace 219 = true := by
  unfold checkStep
  rw [packed_219]
  decide +kernel

theorem packed_220 : pack 3 (original 220) = packedSource 220 := by decide +kernel

theorem step_220 : checkStep 3 original boundedTrace 220 = true := by
  unfold checkStep
  rw [packed_220]
  decide +kernel

theorem packed_221 : pack 3 (original 221) = packedSource 221 := by decide +kernel

theorem step_221 : checkStep 3 original boundedTrace 221 = true := by
  unfold checkStep
  rw [packed_221]
  decide +kernel

theorem packed_222 : pack 3 (original 222) = packedSource 222 := by decide +kernel

theorem step_222 : checkStep 3 original boundedTrace 222 = true := by
  unfold checkStep
  rw [packed_222]
  decide +kernel

theorem packed_223 : pack 3 (original 223) = packedSource 223 := by decide +kernel

theorem step_223 : checkStep 3 original boundedTrace 223 = true := by
  unfold checkStep
  rw [packed_223]
  decide +kernel

theorem checkpoint_27 : runRows 3 512 sourceNat (List.range' 216 8) (state 216) = state 224 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
