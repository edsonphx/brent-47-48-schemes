import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_184 : pack 3 (original 184) = packedSource 184 := by decide +kernel

theorem step_184 : checkStep 3 original boundedTrace 184 = true := by
  unfold checkStep
  rw [packed_184]
  decide +kernel

theorem packed_185 : pack 3 (original 185) = packedSource 185 := by decide +kernel

theorem step_185 : checkStep 3 original boundedTrace 185 = true := by
  unfold checkStep
  rw [packed_185]
  decide +kernel

theorem packed_186 : pack 3 (original 186) = packedSource 186 := by decide +kernel

theorem step_186 : checkStep 3 original boundedTrace 186 = true := by
  unfold checkStep
  rw [packed_186]
  decide +kernel

theorem packed_187 : pack 3 (original 187) = packedSource 187 := by decide +kernel

theorem step_187 : checkStep 3 original boundedTrace 187 = true := by
  unfold checkStep
  rw [packed_187]
  decide +kernel

theorem packed_188 : pack 3 (original 188) = packedSource 188 := by decide +kernel

theorem step_188 : checkStep 3 original boundedTrace 188 = true := by
  unfold checkStep
  rw [packed_188]
  decide +kernel

theorem packed_189 : pack 3 (original 189) = packedSource 189 := by decide +kernel

theorem step_189 : checkStep 3 original boundedTrace 189 = true := by
  unfold checkStep
  rw [packed_189]
  decide +kernel

theorem packed_190 : pack 3 (original 190) = packedSource 190 := by decide +kernel

theorem step_190 : checkStep 3 original boundedTrace 190 = true := by
  unfold checkStep
  rw [packed_190]
  decide +kernel

theorem packed_191 : pack 3 (original 191) = packedSource 191 := by decide +kernel

theorem step_191 : checkStep 3 original boundedTrace 191 = true := by
  unfold checkStep
  rw [packed_191]
  decide +kernel

theorem checkpoint_23 : runRows 3 512 sourceNat (List.range' 184 8) (state 184) = state 192 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
