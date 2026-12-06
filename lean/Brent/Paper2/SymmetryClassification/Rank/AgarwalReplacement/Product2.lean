import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.PackedBounds

/-! Exact packed product, with separately checked coordinate bounds.
All original public product theorems are preserved. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open PackedProduct
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tail_bound_4 : TailBound 4902912 vector4 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_4 : packedTail (2^46 : Int) point vector4 = 0 := by
  decide +kernel

theorem product_4 (e : E48) : evalTail point vector4 e = 0 :=
  evalTail_zero 256 4902912 (2^46) point vector4
    (by norm_num) (by norm_num) packed_point_bound tail_bound_4
    (by norm_num) packed_zero_4 e

private theorem tail_bound_5 : TailBound 4902912 vector5 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_5 : packedTail (2^46 : Int) point vector5 = 0 := by
  decide +kernel

theorem product_5 (e : E48) : evalTail point vector5 e = 0 :=
  evalTail_zero 256 4902912 (2^46) point vector5
    (by norm_num) (by norm_num) packed_point_bound tail_bound_5
    (by norm_num) packed_zero_5 e

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
