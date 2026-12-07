import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_48 : pack 3 (original 48) = packedSource 48 := by decide +kernel

theorem step_48 : checkStep 3 original boundedTrace 48 = true := by
  unfold checkStep
  rw [packed_48]
  decide +kernel

theorem packed_49 : pack 3 (original 49) = packedSource 49 := by decide +kernel

theorem step_49 : checkStep 3 original boundedTrace 49 = true := by
  unfold checkStep
  rw [packed_49]
  decide +kernel

theorem packed_50 : pack 3 (original 50) = packedSource 50 := by decide +kernel

theorem step_50 : checkStep 3 original boundedTrace 50 = true := by
  unfold checkStep
  rw [packed_50]
  decide +kernel

theorem packed_51 : pack 3 (original 51) = packedSource 51 := by decide +kernel

theorem step_51 : checkStep 3 original boundedTrace 51 = true := by
  unfold checkStep
  rw [packed_51]
  decide +kernel

theorem packed_52 : pack 3 (original 52) = packedSource 52 := by decide +kernel

theorem step_52 : checkStep 3 original boundedTrace 52 = true := by
  unfold checkStep
  rw [packed_52]
  decide +kernel

theorem packed_53 : pack 3 (original 53) = packedSource 53 := by decide +kernel

theorem step_53 : checkStep 3 original boundedTrace 53 = true := by
  unfold checkStep
  rw [packed_53]
  decide +kernel

theorem packed_54 : pack 3 (original 54) = packedSource 54 := by decide +kernel

theorem step_54 : checkStep 3 original boundedTrace 54 = true := by
  unfold checkStep
  rw [packed_54]
  decide +kernel

theorem packed_55 : pack 3 (original 55) = packedSource 55 := by decide +kernel

theorem step_55 : checkStep 3 original boundedTrace 55 = true := by
  unfold checkStep
  rw [packed_55]
  decide +kernel

theorem checkpoint_6 : runRows 3 512 sourceNat (List.range' 48 8) (state 48) = state 56 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
