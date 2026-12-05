import Brent.Paper2.Archive.Ambient.Flatten1.Pivot

/-! Mode-1 pivot row j=1: all 256 pairs (i,k) follow structurally. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row01 (i k : Fin 16) : cachedCheck i 1 k = true :=
  pivot_check i k 7

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
