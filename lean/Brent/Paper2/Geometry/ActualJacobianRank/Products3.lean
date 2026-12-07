import Brent.Paper2.Geometry.ActualJacobianRank.PackedProductBounds

/-! Exact signed-radix certificates for the original transverse rows.
Each packed equality covers every one of the 4096 tensor equations;
separate kernel-checked bounds exclude cancellation between coordinates.
Use the smallest power-of-two radix exceeding each proved coefficient bound.
The original decoder bindings and public product statements are unchanged. -/
namespace Brent.Paper2.ActualJacobianKernel

open Brent.Paper2.SymmetryClassification.Rank.PackedProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem tail_bound_6 : TailBound 412 Decoded.vector6 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_6 : packedTail (2^22 : Int) dps48Int Decoded.vector6 = 0 := by
  decide +kernel

theorem decoded_product_6 :
    ∀ e : E48, evaluatedDense Decoded.vector6 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector6 e = 0
  exact evalTail_zero 8 412 (2^22) dps48Int Decoded.vector6
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_6
    (by norm_num) packed_zero_6 e

private theorem tail_bound_7 : TailBound 1272 Decoded.vector7 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_7 : packedTail (2^24 : Int) dps48Int Decoded.vector7 = 0 := by
  decide +kernel

theorem decoded_product_7 :
    ∀ e : E48, evaluatedDense Decoded.vector7 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector7 e = 0
  exact evalTail_zero 8 1272 (2^24) dps48Int Decoded.vector7
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_7
    (by norm_num) packed_zero_7 e

end Brent.Paper2.ActualJacobianKernel
