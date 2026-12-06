import Brent.Paper2.Archive.Ambient.Flatten0.Check
import Brent.Paper2.Archive.Ambient.Certificates.Pivot

namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat SparsePullback
open scoped AmbientChart

private def denominator0Term : Term 6 := (![0,2,0,1,0,0], 1)

private theorem denominator0_literal : embDenPoly 0 = [denominator0Term] := rfl

set_option maxRecDepth 1000000 in
/-- The exact sparse lists at the eight mode-0 pivot rows. This small
finite premise is independent of every residual coordinate. -/
private theorem embedding0_pivot_exact : ∀ a b : Fin 8,
    embPoly 0 (pivots 0 a) b = if a = b then embDenPoly 0 else [] := by
  decide +kernel

/-- All 2,048 pivot-row Boolean checks follow from the common structural
lemma and the residual witness's collision-free support. -/
theorem flatten0_pivot_check (a : Fin 8) (j k : Fin 16)
    (hc : Canonical.CollisionFree (residualPoly (pivots 0 a) j k)) :
    flatten0Certificate (pivots 0 a) j k = true := by
  unfold flatten0Certificate
  rw [denominator0_literal]
  apply pivot_eqCheck denominator0Term a
    (fun b => residualPoly (pivots 0 b) j k)
    (fun b => embPoly 0 (pivots 0 a) b)
  · intro b
    rw [embedding0_pivot_exact, denominator0_literal]
  · exact hc

end Brent.Paper2.Archive.AmbientChart.Certificates
