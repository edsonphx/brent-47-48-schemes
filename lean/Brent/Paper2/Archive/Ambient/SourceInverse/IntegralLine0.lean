import Brent.Paper2.Archive.Ambient.Differential

namespace Brent.Paper2.Archive.AmbientChart.Differential
open Brent.PackedRank

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem source_line_integral_0 (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    (lineDerivative (0 : Fin 6) s m i).den = 1 := by
  revert m i
  fin_cases s <;> decide +kernel

end Brent.Paper2.Archive.AmbientChart.Differential
