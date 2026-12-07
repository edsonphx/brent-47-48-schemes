import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_192 : pack 3 (original 192) = packedSource 192 := by decide +kernel

theorem step_192 : checkStep 3 original boundedTrace 192 = true := by
  unfold checkStep
  rw [packed_192]
  decide +kernel

theorem packed_193 : pack 3 (original 193) = packedSource 193 := by decide +kernel

theorem step_193 : checkStep 3 original boundedTrace 193 = true := by
  unfold checkStep
  rw [packed_193]
  decide +kernel

theorem packed_194 : pack 3 (original 194) = packedSource 194 := by decide +kernel

theorem step_194 : checkStep 3 original boundedTrace 194 = true := by
  unfold checkStep
  rw [packed_194]
  decide +kernel

theorem packed_195 : pack 3 (original 195) = packedSource 195 := by decide +kernel

theorem step_195 : checkStep 3 original boundedTrace 195 = true := by
  unfold checkStep
  rw [packed_195]
  decide +kernel

theorem packed_196 : pack 3 (original 196) = packedSource 196 := by decide +kernel

theorem step_196 : checkStep 3 original boundedTrace 196 = true := by
  unfold checkStep
  rw [packed_196]
  decide +kernel

theorem packed_197 : pack 3 (original 197) = packedSource 197 := by decide +kernel

theorem step_197 : checkStep 3 original boundedTrace 197 = true := by
  unfold checkStep
  rw [packed_197]
  decide +kernel

theorem packed_198 : pack 3 (original 198) = packedSource 198 := by decide +kernel

theorem step_198 : checkStep 3 original boundedTrace 198 = true := by
  unfold checkStep
  rw [packed_198]
  decide +kernel

theorem packed_199 : pack 3 (original 199) = packedSource 199 := by decide +kernel

theorem step_199 : checkStep 3 original boundedTrace 199 = true := by
  unfold checkStep
  rw [packed_199]
  decide +kernel

theorem checkpoint_24 : runRows 3 512 sourceNat (List.range' 192 8) (state 192) = state 200 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
