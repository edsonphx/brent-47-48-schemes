import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_128 : pack 3 (original 128) = packedSource 128 := by decide +kernel

theorem step_128 : checkStep 3 original boundedTrace 128 = true := by
  unfold checkStep
  rw [packed_128]
  decide +kernel

theorem packed_129 : pack 3 (original 129) = packedSource 129 := by decide +kernel

theorem step_129 : checkStep 3 original boundedTrace 129 = true := by
  unfold checkStep
  rw [packed_129]
  decide +kernel

theorem packed_130 : pack 3 (original 130) = packedSource 130 := by decide +kernel

theorem step_130 : checkStep 3 original boundedTrace 130 = true := by
  unfold checkStep
  rw [packed_130]
  decide +kernel

theorem packed_131 : pack 3 (original 131) = packedSource 131 := by decide +kernel

theorem step_131 : checkStep 3 original boundedTrace 131 = true := by
  unfold checkStep
  rw [packed_131]
  decide +kernel

theorem packed_132 : pack 3 (original 132) = packedSource 132 := by decide +kernel

theorem step_132 : checkStep 3 original boundedTrace 132 = true := by
  unfold checkStep
  rw [packed_132]
  decide +kernel

theorem packed_133 : pack 3 (original 133) = packedSource 133 := by decide +kernel

theorem step_133 : checkStep 3 original boundedTrace 133 = true := by
  unfold checkStep
  rw [packed_133]
  decide +kernel

theorem packed_134 : pack 3 (original 134) = packedSource 134 := by decide +kernel

theorem step_134 : checkStep 3 original boundedTrace 134 = true := by
  unfold checkStep
  rw [packed_134]
  decide +kernel

theorem packed_135 : pack 3 (original 135) = packedSource 135 := by decide +kernel

theorem step_135 : checkStep 3 original boundedTrace 135 = true := by
  unfold checkStep
  rw [packed_135]
  decide +kernel

theorem checkpoint_16 : runRows 3 512 sourceNat (List.range' 128 8) (state 128) = state 136 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
