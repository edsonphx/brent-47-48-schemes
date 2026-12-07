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

private theorem tail_bound_0 : TailBound 116 Decoded.vector0 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_0 : packedTail (2^21 : Int) dps48Int Decoded.vector0 = 0 := by
  decide +kernel

theorem decoded_product_0 :
    ∀ e : E48, evaluatedDense Decoded.vector0 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector0 e = 0
  exact evalTail_zero 8 116 (2^21) dps48Int Decoded.vector0
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_0
    (by norm_num) packed_zero_0 e

private theorem tail_bound_1 : TailBound 176 Decoded.vector1 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_1 : packedTail (2^21 : Int) dps48Int Decoded.vector1 = 0 := by
  decide +kernel

theorem decoded_product_1 :
    ∀ e : E48, evaluatedDense Decoded.vector1 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector1 e = 0
  exact evalTail_zero 8 176 (2^21) dps48Int Decoded.vector1
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_1
    (by norm_num) packed_zero_1 e

end Brent.Paper2.ActualJacobianKernel
