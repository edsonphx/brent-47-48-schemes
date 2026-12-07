import Brent.Paper2.Archive.Ambient.Flatten1.Pivot

/-! Mode-1 pivot row j=12: all 256 pairs (i,k) follow structurally. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row12 (i k : Fin 16) : cachedCheck i 12 k = true :=
  pivot_check i k 0

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
