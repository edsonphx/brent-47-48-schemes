import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_72 : pack 3 (original 72) = packedSource 72 := by decide +kernel

theorem step_72 : checkStep 3 original boundedTrace 72 = true := by
  unfold checkStep
  rw [packed_72]
  decide +kernel

theorem packed_73 : pack 3 (original 73) = packedSource 73 := by decide +kernel

theorem step_73 : checkStep 3 original boundedTrace 73 = true := by
  unfold checkStep
  rw [packed_73]
  decide +kernel

theorem packed_74 : pack 3 (original 74) = packedSource 74 := by decide +kernel

theorem step_74 : checkStep 3 original boundedTrace 74 = true := by
  unfold checkStep
  rw [packed_74]
  decide +kernel

theorem packed_75 : pack 3 (original 75) = packedSource 75 := by decide +kernel

theorem step_75 : checkStep 3 original boundedTrace 75 = true := by
  unfold checkStep
  rw [packed_75]
  decide +kernel

theorem packed_76 : pack 3 (original 76) = packedSource 76 := by decide +kernel

theorem step_76 : checkStep 3 original boundedTrace 76 = true := by
  unfold checkStep
  rw [packed_76]
  decide +kernel

theorem packed_77 : pack 3 (original 77) = packedSource 77 := by decide +kernel

theorem step_77 : checkStep 3 original boundedTrace 77 = true := by
  unfold checkStep
  rw [packed_77]
  decide +kernel

theorem packed_78 : pack 3 (original 78) = packedSource 78 := by decide +kernel

theorem step_78 : checkStep 3 original boundedTrace 78 = true := by
  unfold checkStep
  rw [packed_78]
  decide +kernel

theorem packed_79 : pack 3 (original 79) = packedSource 79 := by decide +kernel

theorem step_79 : checkStep 3 original boundedTrace 79 = true := by
  unfold checkStep
  rw [packed_79]
  decide +kernel

theorem checkpoint_9 : runRows 3 512 sourceNat (List.range' 72 8) (state 72) = state 80 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
