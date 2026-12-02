import Brent.Paper2.Nonlinear.CommonGauge
import Brent.Paper2.Residual.ActualAnchorPhysical

namespace Brent.Paper2.Geometry.GaugeSignAudit
open Nonlinear OriginalFrames OriginalTotal
open scoped BigOperators

/-- The former upper gauge is not the common mode conjugation.
This closed rational calculation is a counterexample, not an
argument for a generic identity. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem legacy_upper_wrong :
    diagonalG (K:=Rat) 3 5 6 3 4 *
      pencil (graphModuli (K:=Rat) 3 5 6 3 (-2275/5696)) 0 0 4 6 /
      (diagonalG (K:=Rat) 3 5 6 3 6*diagonalC (-2275/5696) 6)*
        upperSign 0 6 ≠
      upper ⟨(3:Rat),5,6,3,0,0⟩ 0 4 6 := by decide +kernel

end Brent.Paper2.Geometry.GaugeSignAudit
