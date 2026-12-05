import Brent.Paper2.Geometry.ActualJacobianRank.VectorDefinitions
import Brent.Paper2.SymmetryClassification.Rank.PackedProduct

/-! A shared coordinate bound for the original integral DPS48 factors.
The packed checker proves exact integer zero, not zero modulo a prime. -/
namespace Brent.Paper2.ActualJacobianKernel

open Brent.Paper2.SymmetryClassification.Rank.PackedProduct

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem actual_packed_point_bound : PointBound 8 dps48Int := by
  unfold PointBound
  intro s
  fin_cases s <;> decide +kernel

end Brent.Paper2.ActualJacobianKernel
