import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.PackedBounds

/-! Exact packed product, with separately checked coordinate bounds.
All original public product theorems are preserved. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open PackedProduct
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tail_bound_0 : TailBound 4902912 vector0 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_0 : packedTail (2^46 : Int) point vector0 = 0 := by
  decide +kernel

theorem product_0 (e : E48) : evalTail point vector0 e = 0 :=
  evalTail_zero 256 4902912 (2^46) point vector0
    (by norm_num) (by norm_num) packed_point_bound tail_bound_0
    (by norm_num) packed_zero_0 e

private theorem tail_bound_1 : TailBound 4902912 vector1 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_1 : packedTail (2^46 : Int) point vector1 = 0 := by
  decide +kernel

theorem product_1 (e : E48) : evalTail point vector1 e = 0 :=
  evalTail_zero 256 4902912 (2^46) point vector1
    (by norm_num) (by norm_num) packed_point_bound tail_bound_1
    (by norm_num) packed_zero_1 e

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
