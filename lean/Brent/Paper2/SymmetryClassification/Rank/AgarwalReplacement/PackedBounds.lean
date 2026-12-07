import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.Data
import Brent.Paper2.SymmetryClassification.Rank.PackedProduct

namespace Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
open PackedProduct
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem packed_point_bound : PointBound 256 point := by
  unfold PointBound
  intro s
  fin_cases s <;> decide +kernel

end Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement
