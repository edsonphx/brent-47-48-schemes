import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.PackedBounds
import Brent.Paper2.SymmetryClassification.Rank.PackedTensorIdentity

/-! Preserve the original exact tensor theorem while reusing the
independently checked packed point and shared standard tensor. -/
namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo

open PackedTensorIdentity
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem packed_tensor : packedPointTensor radix point =
    128 * packedStandard := by
  decide +kernel

theorem tensor_exact (a b c : MatEntry) :
    point.entry a b c = 128 * matrixMultiplicationEntry Int a b c :=
  tensor_exact_of_packed 120 128 point (by norm_num) packed_point_bound
    (by norm_num [radix]) packed_tensor a b c

end Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo
