import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_32 : pack 3 (original 32) = packedSource 32 := by decide +kernel

theorem step_32 : checkStep 3 original boundedTrace 32 = true := by
  unfold checkStep
  rw [packed_32]
  decide +kernel

theorem packed_33 : pack 3 (original 33) = packedSource 33 := by decide +kernel

theorem step_33 : checkStep 3 original boundedTrace 33 = true := by
  unfold checkStep
  rw [packed_33]
  decide +kernel

theorem packed_34 : pack 3 (original 34) = packedSource 34 := by decide +kernel

theorem step_34 : checkStep 3 original boundedTrace 34 = true := by
  unfold checkStep
  rw [packed_34]
  decide +kernel

theorem packed_35 : pack 3 (original 35) = packedSource 35 := by decide +kernel

theorem step_35 : checkStep 3 original boundedTrace 35 = true := by
  unfold checkStep
  rw [packed_35]
  decide +kernel

theorem packed_36 : pack 3 (original 36) = packedSource 36 := by decide +kernel

theorem step_36 : checkStep 3 original boundedTrace 36 = true := by
  unfold checkStep
  rw [packed_36]
  decide +kernel

theorem packed_37 : pack 3 (original 37) = packedSource 37 := by decide +kernel

theorem step_37 : checkStep 3 original boundedTrace 37 = true := by
  unfold checkStep
  rw [packed_37]
  decide +kernel

theorem packed_38 : pack 3 (original 38) = packedSource 38 := by decide +kernel

theorem step_38 : checkStep 3 original boundedTrace 38 = true := by
  unfold checkStep
  rw [packed_38]
  decide +kernel

theorem packed_39 : pack 3 (original 39) = packedSource 39 := by decide +kernel

theorem step_39 : checkStep 3 original boundedTrace 39 = true := by
  unfold checkStep
  rw [packed_39]
  decide +kernel

theorem checkpoint_4 : runRows 3 512 sourceNat (List.range' 32 8) (state 32) = state 40 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
