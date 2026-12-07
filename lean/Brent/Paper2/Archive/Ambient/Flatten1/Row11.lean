import Brent.Paper2.Archive.Ambient.Flatten1.Pivot

/-! Mode-1 pivot row j=11: all 256 pairs (i,k) follow structurally. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row11 (i k : Fin 16) : cachedCheck i 11 k = true :=
  pivot_check i k 6

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
