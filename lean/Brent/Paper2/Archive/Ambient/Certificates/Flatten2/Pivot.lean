import Brent.Paper2.Archive.Ambient.Certificates.Pivot
import Brent.Paper2.Archive.Ambient.Certificates.ResidualCanonical
import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Check

/-! Structural mode-2 pivot verification. The only coordinate-dependent
premise is collision freedom of the literal residual, certified by adjacent
packed-key comparisons. The shared conditional completeness theorem then
proves the original Boolean result without multiplying residual polynomials.

This extension is source-reviewed; compilation was deliberately deferred
after the user's instruction to stop builds and deliver code. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private def denominator2Term : Term 6 := (![1,1,0,0,1,0],1)

private theorem denominator2_literal : embDenPoly 2 = [denominator2Term] := rfl

/-- Exact list identity, stronger than the existing denotation identity. -/
private theorem mode2_pivot_entries : ∀ a b : Fin 8,
    embPoly 2 (pivots 2 a) b = (if a=b then embDenPoly 2 else []) := by
  decide +kernel

theorem flatten2Check_pivot (i j : Fin 16) (a : Fin 8)
    (hc : Canonical.CollisionFree (residualPoly i j (pivots 2 a))) :
    flatten2Check i j (pivots 2 a)=true := by
  unfold flatten2Check flatten2Poly
  rw [denominator2_literal]
  apply pivot_eqCheck denominator2Term a
    (fun b => residualPoly i j (pivots 2 b))
    (fun b => embPoly 2 (pivots 2 a) b)
  · intro b
    rw [mode2_pivot_entries, denominator2_literal]
  · exact hc

theorem flatten2Check_pivot_certified (i j : Fin 16) (a : Fin 8) :
    flatten2Check i j (pivots 2 a)=true :=
  flatten2Check_pivot i j a (residual_collisionFree i j (pivots 2 a))

end Brent.Paper2.Archive.AmbientChart.Certificates
