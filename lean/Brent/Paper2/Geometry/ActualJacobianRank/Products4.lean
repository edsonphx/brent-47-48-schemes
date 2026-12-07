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

private theorem tail_bound_8 : TailBound 3104 Decoded.vector8 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_8 : packedTail (2^25 : Int) dps48Int Decoded.vector8 = 0 := by
  decide +kernel

theorem decoded_product_8 :
    ∀ e : E48, evaluatedDense Decoded.vector8 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector8 e = 0
  exact evalTail_zero 8 3104 (2^25) dps48Int Decoded.vector8
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_8
    (by norm_num) packed_zero_8 e

private theorem tail_bound_9 : TailBound 21524 Decoded.vector9 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_9 : packedTail (2^28 : Int) dps48Int Decoded.vector9 = 0 := by
  decide +kernel

theorem decoded_product_9 :
    ∀ e : E48, evaluatedDense Decoded.vector9 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector9 e = 0
  exact evalTail_zero 8 21524 (2^28) dps48Int Decoded.vector9
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_9
    (by norm_num) packed_zero_9 e

end Brent.Paper2.ActualJacobianKernel
