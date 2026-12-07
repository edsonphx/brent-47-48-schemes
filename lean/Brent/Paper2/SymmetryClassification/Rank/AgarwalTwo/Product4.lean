import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.PackedBounds

/-! Exact packed product, with separately checked coordinate bounds.
All original public product theorems are preserved. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo
open PackedProduct
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tail_bound_8 : TailBound 114576 vector8 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_8 : packedTail (2^38 : Int) point vector8 = 0 := by
  decide +kernel

theorem product_8 (e : E48) : evalTail point vector8 e = 0 :=
  evalTail_zero 120 114576 (2^38) point vector8
    (by norm_num) (by norm_num) packed_point_bound tail_bound_8
    (by norm_num) packed_zero_8 e

private theorem tail_bound_9 : TailBound 114576 vector9 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_9 : packedTail (2^38 : Int) point vector9 = 0 := by
  decide +kernel

theorem product_9 (e : E48) : evalTail point vector9 e = 0 :=
  evalTail_zero 120 114576 (2^38) point vector9
    (by norm_num) (by norm_num) packed_point_bound tail_bound_9
    (by norm_num) packed_zero_9 e

end Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo
