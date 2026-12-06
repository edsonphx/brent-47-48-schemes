import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_208 : pack 3 (original 208) = packedSource 208 := by decide +kernel

theorem step_208 : checkStep 3 original boundedTrace 208 = true := by
  unfold checkStep
  rw [packed_208]
  decide +kernel

theorem packed_209 : pack 3 (original 209) = packedSource 209 := by decide +kernel

theorem step_209 : checkStep 3 original boundedTrace 209 = true := by
  unfold checkStep
  rw [packed_209]
  decide +kernel

theorem packed_210 : pack 3 (original 210) = packedSource 210 := by decide +kernel

theorem step_210 : checkStep 3 original boundedTrace 210 = true := by
  unfold checkStep
  rw [packed_210]
  decide +kernel

theorem packed_211 : pack 3 (original 211) = packedSource 211 := by decide +kernel

theorem step_211 : checkStep 3 original boundedTrace 211 = true := by
  unfold checkStep
  rw [packed_211]
  decide +kernel

theorem packed_212 : pack 3 (original 212) = packedSource 212 := by decide +kernel

theorem step_212 : checkStep 3 original boundedTrace 212 = true := by
  unfold checkStep
  rw [packed_212]
  decide +kernel

theorem packed_213 : pack 3 (original 213) = packedSource 213 := by decide +kernel

theorem step_213 : checkStep 3 original boundedTrace 213 = true := by
  unfold checkStep
  rw [packed_213]
  decide +kernel

theorem packed_214 : pack 3 (original 214) = packedSource 214 := by decide +kernel

theorem step_214 : checkStep 3 original boundedTrace 214 = true := by
  unfold checkStep
  rw [packed_214]
  decide +kernel

theorem packed_215 : pack 3 (original 215) = packedSource 215 := by decide +kernel

theorem step_215 : checkStep 3 original boundedTrace 215 = true := by
  unfold checkStep
  rw [packed_215]
  decide +kernel

theorem checkpoint_26 : runRows 3 512 sourceNat (List.range' 208 8) (state 208) = state 216 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
