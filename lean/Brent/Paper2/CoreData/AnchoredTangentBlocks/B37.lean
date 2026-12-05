import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_296 : pack 3 (original 296) = packedSource 296 := by decide +kernel

theorem step_296 : checkStep 3 original boundedTrace 296 = true := by
  unfold checkStep
  rw [packed_296]
  decide +kernel

theorem packed_297 : pack 3 (original 297) = packedSource 297 := by decide +kernel

theorem step_297 : checkStep 3 original boundedTrace 297 = true := by
  unfold checkStep
  rw [packed_297]
  decide +kernel

theorem packed_298 : pack 3 (original 298) = packedSource 298 := by decide +kernel

theorem step_298 : checkStep 3 original boundedTrace 298 = true := by
  unfold checkStep
  rw [packed_298]
  decide +kernel

theorem packed_299 : pack 3 (original 299) = packedSource 299 := by decide +kernel

theorem step_299 : checkStep 3 original boundedTrace 299 = true := by
  unfold checkStep
  rw [packed_299]
  decide +kernel

theorem packed_300 : pack 3 (original 300) = packedSource 300 := by decide +kernel

theorem step_300 : checkStep 3 original boundedTrace 300 = true := by
  unfold checkStep
  rw [packed_300]
  decide +kernel

theorem packed_301 : pack 3 (original 301) = packedSource 301 := by decide +kernel

theorem step_301 : checkStep 3 original boundedTrace 301 = true := by
  unfold checkStep
  rw [packed_301]
  decide +kernel

theorem packed_302 : pack 3 (original 302) = packedSource 302 := by decide +kernel

theorem step_302 : checkStep 3 original boundedTrace 302 = true := by
  unfold checkStep
  rw [packed_302]
  decide +kernel

theorem packed_303 : pack 3 (original 303) = packedSource 303 := by decide +kernel

theorem step_303 : checkStep 3 original boundedTrace 303 = true := by
  unfold checkStep
  rw [packed_303]
  decide +kernel

theorem checkpoint_37 : runRows 3 512 sourceNat (List.range' 296 8) (state 296) = state 304 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
