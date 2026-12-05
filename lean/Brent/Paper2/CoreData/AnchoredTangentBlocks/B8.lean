import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_64 : pack 3 (original 64) = packedSource 64 := by decide +kernel

theorem step_64 : checkStep 3 original boundedTrace 64 = true := by
  unfold checkStep
  rw [packed_64]
  decide +kernel

theorem packed_65 : pack 3 (original 65) = packedSource 65 := by decide +kernel

theorem step_65 : checkStep 3 original boundedTrace 65 = true := by
  unfold checkStep
  rw [packed_65]
  decide +kernel

theorem packed_66 : pack 3 (original 66) = packedSource 66 := by decide +kernel

theorem step_66 : checkStep 3 original boundedTrace 66 = true := by
  unfold checkStep
  rw [packed_66]
  decide +kernel

theorem packed_67 : pack 3 (original 67) = packedSource 67 := by decide +kernel

theorem step_67 : checkStep 3 original boundedTrace 67 = true := by
  unfold checkStep
  rw [packed_67]
  decide +kernel

theorem packed_68 : pack 3 (original 68) = packedSource 68 := by decide +kernel

theorem step_68 : checkStep 3 original boundedTrace 68 = true := by
  unfold checkStep
  rw [packed_68]
  decide +kernel

theorem packed_69 : pack 3 (original 69) = packedSource 69 := by decide +kernel

theorem step_69 : checkStep 3 original boundedTrace 69 = true := by
  unfold checkStep
  rw [packed_69]
  decide +kernel

theorem packed_70 : pack 3 (original 70) = packedSource 70 := by decide +kernel

theorem step_70 : checkStep 3 original boundedTrace 70 = true := by
  unfold checkStep
  rw [packed_70]
  decide +kernel

theorem packed_71 : pack 3 (original 71) = packedSource 71 := by decide +kernel

theorem step_71 : checkStep 3 original boundedTrace 71 = true := by
  unfold checkStep
  rw [packed_71]
  decide +kernel

theorem checkpoint_8 : runRows 3 512 sourceNat (List.range' 64 8) (state 64) = state 72 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
