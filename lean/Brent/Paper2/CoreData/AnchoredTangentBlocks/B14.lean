import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_112 : pack 3 (original 112) = packedSource 112 := by decide +kernel

theorem step_112 : checkStep 3 original boundedTrace 112 = true := by
  unfold checkStep
  rw [packed_112]
  decide +kernel

theorem packed_113 : pack 3 (original 113) = packedSource 113 := by decide +kernel

theorem step_113 : checkStep 3 original boundedTrace 113 = true := by
  unfold checkStep
  rw [packed_113]
  decide +kernel

theorem packed_114 : pack 3 (original 114) = packedSource 114 := by decide +kernel

theorem step_114 : checkStep 3 original boundedTrace 114 = true := by
  unfold checkStep
  rw [packed_114]
  decide +kernel

theorem packed_115 : pack 3 (original 115) = packedSource 115 := by decide +kernel

theorem step_115 : checkStep 3 original boundedTrace 115 = true := by
  unfold checkStep
  rw [packed_115]
  decide +kernel

theorem packed_116 : pack 3 (original 116) = packedSource 116 := by decide +kernel

theorem step_116 : checkStep 3 original boundedTrace 116 = true := by
  unfold checkStep
  rw [packed_116]
  decide +kernel

theorem packed_117 : pack 3 (original 117) = packedSource 117 := by decide +kernel

theorem step_117 : checkStep 3 original boundedTrace 117 = true := by
  unfold checkStep
  rw [packed_117]
  decide +kernel

theorem packed_118 : pack 3 (original 118) = packedSource 118 := by decide +kernel

theorem step_118 : checkStep 3 original boundedTrace 118 = true := by
  unfold checkStep
  rw [packed_118]
  decide +kernel

theorem packed_119 : pack 3 (original 119) = packedSource 119 := by decide +kernel

theorem step_119 : checkStep 3 original boundedTrace 119 = true := by
  unfold checkStep
  rw [packed_119]
  decide +kernel

theorem checkpoint_14 : runRows 3 512 sourceNat (List.range' 112 8) (state 112) = state 120 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
