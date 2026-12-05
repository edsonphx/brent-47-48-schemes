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

private theorem tail_bound_2 : TailBound 120 Decoded.vector2 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_2 : packedTail (2^21 : Int) dps48Int Decoded.vector2 = 0 := by
  decide +kernel

theorem decoded_product_2 :
    ∀ e : E48, evaluatedDense Decoded.vector2 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector2 e = 0
  exact evalTail_zero 8 120 (2^21) dps48Int Decoded.vector2
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_2
    (by norm_num) packed_zero_2 e

private theorem tail_bound_3 : TailBound 272 Decoded.vector3 := by
  unfold TailBound
  intro s
  fin_cases s <;> decide +kernel

private theorem packed_zero_3 : packedTail (2^22 : Int) dps48Int Decoded.vector3 = 0 := by
  decide +kernel

theorem decoded_product_3 :
    ∀ e : E48, evaluatedDense Decoded.vector3 e = 0 := by
  intro e
  change Brent.Paper2.SymmetryClassification.Rank.evalTail dps48Int Decoded.vector3 e = 0
  exact evalTail_zero 8 272 (2^22) dps48Int Decoded.vector3
    (by norm_num) (by norm_num) actual_packed_point_bound tail_bound_3
    (by norm_num) packed_zero_3 e

end Brent.Paper2.ActualJacobianKernel
