import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_144 : pack 3 (original 144) = packedSource 144 := by decide +kernel

theorem step_144 : checkStep 3 original boundedTrace 144 = true := by
  unfold checkStep
  rw [packed_144]
  decide +kernel

theorem packed_145 : pack 3 (original 145) = packedSource 145 := by decide +kernel

theorem step_145 : checkStep 3 original boundedTrace 145 = true := by
  unfold checkStep
  rw [packed_145]
  decide +kernel

theorem packed_146 : pack 3 (original 146) = packedSource 146 := by decide +kernel

theorem step_146 : checkStep 3 original boundedTrace 146 = true := by
  unfold checkStep
  rw [packed_146]
  decide +kernel

theorem packed_147 : pack 3 (original 147) = packedSource 147 := by decide +kernel

theorem step_147 : checkStep 3 original boundedTrace 147 = true := by
  unfold checkStep
  rw [packed_147]
  decide +kernel

theorem packed_148 : pack 3 (original 148) = packedSource 148 := by decide +kernel

theorem step_148 : checkStep 3 original boundedTrace 148 = true := by
  unfold checkStep
  rw [packed_148]
  decide +kernel

theorem packed_149 : pack 3 (original 149) = packedSource 149 := by decide +kernel

theorem step_149 : checkStep 3 original boundedTrace 149 = true := by
  unfold checkStep
  rw [packed_149]
  decide +kernel

theorem packed_150 : pack 3 (original 150) = packedSource 150 := by decide +kernel

theorem step_150 : checkStep 3 original boundedTrace 150 = true := by
  unfold checkStep
  rw [packed_150]
  decide +kernel

theorem packed_151 : pack 3 (original 151) = packedSource 151 := by decide +kernel

theorem step_151 : checkStep 3 original boundedTrace 151 = true := by
  unfold checkStep
  rw [packed_151]
  decide +kernel

theorem checkpoint_18 : runRows 3 512 sourceNat (List.range' 144 8) (state 144) = state 152 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
