import Brent.Paper2.CoreData.AnchoredTangentWitness

namespace Brent.Paper2.ActualCore.AnchoredTangent
open Brent.PackedRank
open Brent.PackedRank.Bounded
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_104 : pack 3 (original 104) = packedSource 104 := by decide +kernel

theorem step_104 : checkStep 3 original boundedTrace 104 = true := by
  unfold checkStep
  rw [packed_104]
  decide +kernel

theorem packed_105 : pack 3 (original 105) = packedSource 105 := by decide +kernel

theorem step_105 : checkStep 3 original boundedTrace 105 = true := by
  unfold checkStep
  rw [packed_105]
  decide +kernel

theorem packed_106 : pack 3 (original 106) = packedSource 106 := by decide +kernel

theorem step_106 : checkStep 3 original boundedTrace 106 = true := by
  unfold checkStep
  rw [packed_106]
  decide +kernel

theorem packed_107 : pack 3 (original 107) = packedSource 107 := by decide +kernel

theorem step_107 : checkStep 3 original boundedTrace 107 = true := by
  unfold checkStep
  rw [packed_107]
  decide +kernel

theorem packed_108 : pack 3 (original 108) = packedSource 108 := by decide +kernel

theorem step_108 : checkStep 3 original boundedTrace 108 = true := by
  unfold checkStep
  rw [packed_108]
  decide +kernel

theorem packed_109 : pack 3 (original 109) = packedSource 109 := by decide +kernel

theorem step_109 : checkStep 3 original boundedTrace 109 = true := by
  unfold checkStep
  rw [packed_109]
  decide +kernel

theorem packed_110 : pack 3 (original 110) = packedSource 110 := by decide +kernel

theorem step_110 : checkStep 3 original boundedTrace 110 = true := by
  unfold checkStep
  rw [packed_110]
  decide +kernel

theorem packed_111 : pack 3 (original 111) = packedSource 111 := by decide +kernel

theorem step_111 : checkStep 3 original boundedTrace 111 = true := by
  unfold checkStep
  rw [packed_111]
  decide +kernel

theorem checkpoint_13 : runRows 3 512 sourceNat (List.range' 104 8) (state 104) = state 112 := by decide +kernel

end Brent.Paper2.ActualCore.AnchoredTangent
