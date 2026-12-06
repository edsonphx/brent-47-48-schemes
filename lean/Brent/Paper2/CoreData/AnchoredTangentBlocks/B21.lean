import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_168 : pack 3 (original 168) = packedSource 168 := by decide +kernel

theorem step_168 : checkStep 3 original boundedTrace 168 = true := by
  unfold checkStep
  rw [packed_168]
  decide +kernel

theorem packed_169 : pack 3 (original 169) = packedSource 169 := by decide +kernel

theorem step_169 : checkStep 3 original boundedTrace 169 = true := by
  unfold checkStep
  rw [packed_169]
  decide +kernel

theorem packed_170 : pack 3 (original 170) = packedSource 170 := by decide +kernel

theorem step_170 : checkStep 3 original boundedTrace 170 = true := by
  unfold checkStep
  rw [packed_170]
  decide +kernel

theorem packed_171 : pack 3 (original 171) = packedSource 171 := by decide +kernel

theorem step_171 : checkStep 3 original boundedTrace 171 = true := by
  unfold checkStep
  rw [packed_171]
  decide +kernel

theorem packed_172 : pack 3 (original 172) = packedSource 172 := by decide +kernel

theorem step_172 : checkStep 3 original boundedTrace 172 = true := by
  unfold checkStep
  rw [packed_172]
  decide +kernel

theorem packed_173 : pack 3 (original 173) = packedSource 173 := by decide +kernel

theorem step_173 : checkStep 3 original boundedTrace 173 = true := by
  unfold checkStep
  rw [packed_173]
  decide +kernel

theorem packed_174 : pack 3 (original 174) = packedSource 174 := by decide +kernel

theorem step_174 : checkStep 3 original boundedTrace 174 = true := by
  unfold checkStep
  rw [packed_174]
  decide +kernel

theorem packed_175 : pack 3 (original 175) = packedSource 175 := by decide +kernel

theorem step_175 : checkStep 3 original boundedTrace 175 = true := by
  unfold checkStep
  rw [packed_175]
  decide +kernel

theorem checkpoint_21 : runRows 3 512 sourceNat (List.range' 168 8) (state 168) = state 176 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
