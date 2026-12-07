import Brent.Paper2.Archive.Ambient.ProjectedBasis.Bindings0
import Brent.Paper2.Archive.Ambient.ProjectedBasis.Bindings1
import Brent.Paper2.Archive.Ambient.ProjectedBasis.Bindings2

/-! Opaque equality certificates let all 512 projected checks reuse the
common denominator and projected outer entries without reconstructing them.
All original ambient definitions remain unchanged. -/
namespace Brent.Paper2.Archive.AmbientChart.ProjectedBasis
open SparseRat
set_option Elab.async false

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem denominator_binding : denominator = denominatorValue := by
  apply eq_of_tableExponents
  kernel_rfl

theorem outer_binding (q : Fin 32) (m : Fin 3) (a : Fin 8) :
    outer q m (pivots m a) = outerValue q m a := by
  fin_cases m
  · exact outerMode0_binding q a
  · exact outerMode1_binding q a
  · exact outerMode2_binding q a

end Brent.Paper2.Archive.AmbientChart.ProjectedBasis
