import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_88 : pack 3 (original 88) = packedSource 88 := by decide +kernel

theorem step_88 : checkStep 3 original boundedTrace 88 = true := by
  unfold checkStep
  rw [packed_88]
  decide +kernel

theorem packed_89 : pack 3 (original 89) = packedSource 89 := by decide +kernel

theorem step_89 : checkStep 3 original boundedTrace 89 = true := by
  unfold checkStep
  rw [packed_89]
  decide +kernel

theorem packed_90 : pack 3 (original 90) = packedSource 90 := by decide +kernel

theorem step_90 : checkStep 3 original boundedTrace 90 = true := by
  unfold checkStep
  rw [packed_90]
  decide +kernel

theorem packed_91 : pack 3 (original 91) = packedSource 91 := by decide +kernel

theorem step_91 : checkStep 3 original boundedTrace 91 = true := by
  unfold checkStep
  rw [packed_91]
  decide +kernel

theorem packed_92 : pack 3 (original 92) = packedSource 92 := by decide +kernel

theorem step_92 : checkStep 3 original boundedTrace 92 = true := by
  unfold checkStep
  rw [packed_92]
  decide +kernel

theorem packed_93 : pack 3 (original 93) = packedSource 93 := by decide +kernel

theorem step_93 : checkStep 3 original boundedTrace 93 = true := by
  unfold checkStep
  rw [packed_93]
  decide +kernel

theorem packed_94 : pack 3 (original 94) = packedSource 94 := by decide +kernel

theorem step_94 : checkStep 3 original boundedTrace 94 = true := by
  unfold checkStep
  rw [packed_94]
  decide +kernel

theorem packed_95 : pack 3 (original 95) = packedSource 95 := by decide +kernel

theorem step_95 : checkStep 3 original boundedTrace 95 = true := by
  unfold checkStep
  rw [packed_95]
  decide +kernel

theorem checkpoint_11 : runRows 3 512 sourceNat (List.range' 88 8) (state 88) = state 96 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
