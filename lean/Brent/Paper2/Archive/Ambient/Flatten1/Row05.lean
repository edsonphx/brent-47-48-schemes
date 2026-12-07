import Brent.Paper2.Archive.Ambient.Flatten1.Pivot

/-! Mode-1 pivot row j=5: all 256 pairs (i,k) follow structurally. -/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate

theorem row05 (i k : Fin 16) : cachedCheck i 5 k = true :=
  pivot_check i k 2

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
