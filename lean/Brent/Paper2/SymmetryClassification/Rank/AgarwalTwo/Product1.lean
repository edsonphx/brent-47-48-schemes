import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.PackedBounds

/-! Exact packed product, with separately checked coordinate bounds.
All original public product theorems are preserved. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo
open PackedProduct
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tail_bound_2 : TailBound 114576 vector2 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_2 : packedTail (2^38 : Int) point vector2 = 0 := by
  decide +kernel

theorem product_2 (e : E48) : evalTail point vector2 e = 0 :=
  evalTail_zero 120 114576 (2^38) point vector2
    (by norm_num) (by norm_num) packed_point_bound tail_bound_2
    (by norm_num) packed_zero_2 e

private theorem tail_bound_3 : TailBound 114576 vector3 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_3 : packedTail (2^38 : Int) point vector3 = 0 := by
  decide +kernel

theorem product_3 (e : E48) : evalTail point vector3 e = 0 :=
  evalTail_zero 120 114576 (2^38) point vector3
    (by norm_num) (by norm_num) packed_point_bound tail_bound_3
    (by norm_num) packed_zero_3 e

end Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo
