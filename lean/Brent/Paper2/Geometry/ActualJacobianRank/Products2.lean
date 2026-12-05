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

private theorem tail_bound_4 : TailBound 2056 Decoded.vector4 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_4 : packedTail (2^25 : Int) dps48Int Decoded.vector4 = 0 := by
  decide +kernel

theorem decoded_product_4 :
    ∀ e : E48, evaluatedDense Decoded.vector4 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector4 e = 0
  exact evalTail_zero 8 2056 (2^25) dps48Int Decoded.vector4
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_4
    (by norm_num) packed_zero_4 e

private theorem tail_bound_5 : TailBound 824 Decoded.vector5 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_5 : packedTail (2^23 : Int) dps48Int Decoded.vector5 = 0 := by
  decide +kernel

theorem decoded_product_5 :
    ∀ e : E48, evaluatedDense Decoded.vector5 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector5 e = 0
  exact evalTail_zero 8 824 (2^23) dps48Int Decoded.vector5
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_5
    (by norm_num) packed_zero_5 e

end Brent.Paper2.ActualJacobianKernel
