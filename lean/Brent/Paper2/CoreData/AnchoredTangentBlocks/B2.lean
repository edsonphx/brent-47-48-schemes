import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_16 : pack 3 (original 16) = packedSource 16 := by decide +kernel

theorem step_16 : checkStep 3 original boundedTrace 16 = true := by
  unfold checkStep
  rw [packed_16]
  decide +kernel

theorem packed_17 : pack 3 (original 17) = packedSource 17 := by decide +kernel

theorem step_17 : checkStep 3 original boundedTrace 17 = true := by
  unfold checkStep
  rw [packed_17]
  decide +kernel

theorem packed_18 : pack 3 (original 18) = packedSource 18 := by decide +kernel

theorem step_18 : checkStep 3 original boundedTrace 18 = true := by
  unfold checkStep
  rw [packed_18]
  decide +kernel

theorem packed_19 : pack 3 (original 19) = packedSource 19 := by decide +kernel

theorem step_19 : checkStep 3 original boundedTrace 19 = true := by
  unfold checkStep
  rw [packed_19]
  decide +kernel

theorem packed_20 : pack 3 (original 20) = packedSource 20 := by decide +kernel

theorem step_20 : checkStep 3 original boundedTrace 20 = true := by
  unfold checkStep
  rw [packed_20]
  decide +kernel

theorem packed_21 : pack 3 (original 21) = packedSource 21 := by decide +kernel

theorem step_21 : checkStep 3 original boundedTrace 21 = true := by
  unfold checkStep
  rw [packed_21]
  decide +kernel

theorem packed_22 : pack 3 (original 22) = packedSource 22 := by decide +kernel

theorem step_22 : checkStep 3 original boundedTrace 22 = true := by
  unfold checkStep
  rw [packed_22]
  decide +kernel

theorem packed_23 : pack 3 (original 23) = packedSource 23 := by decide +kernel

theorem step_23 : checkStep 3 original boundedTrace 23 = true := by
  unfold checkStep
  rw [packed_23]
  decide +kernel

theorem checkpoint_2 : runRows 3 512 sourceNat (List.range' 16 8) (state 16) = state 24 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
