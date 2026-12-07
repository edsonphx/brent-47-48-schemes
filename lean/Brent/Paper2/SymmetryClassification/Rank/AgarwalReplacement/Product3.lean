import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.PackedBounds

/-! Exact packed product, with separately checked coordinate bounds.
All original public product theorems are preserved. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open PackedProduct
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tail_bound_6 : TailBound 4902912 vector6 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_6 : packedTail (2^46 : Int) point vector6 = 0 := by
  decide +kernel

theorem product_6 (e : E48) : evalTail point vector6 e = 0 :=
  evalTail_zero 256 4902912 (2^46) point vector6
    (by norm_num) (by norm_num) packed_point_bound tail_bound_6
    (by norm_num) packed_zero_6 e

private theorem tail_bound_7 : TailBound 4902912 vector7 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_7 : packedTail (2^46 : Int) point vector7 = 0 := by
  decide +kernel

theorem product_7 (e : E48) : evalTail point vector7 e = 0 :=
  evalTail_zero 256 4902912 (2^46) point vector7
    (by norm_num) (by norm_num) packed_point_bound tail_bound_7
    (by norm_num) packed_zero_7 e

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
