import Brent.Paper2.Archive.Ambient.Flatten1.Check
import Brent.Paper2.Archive.Ambient.Certificates.Pivot
import Brent.Paper2.Archive.Ambient.Certificates.ResidualCanonical

/-! Structural mode-1 Boolean checks at all eight pivot rows.

The exact embedding-row certificate and the residual's collision-free
support supply the hypotheses of `pivot_eqCheck`.  The latter proves the
original Boolean algorithm succeeds, rather than assuming a converse of
polynomial-denotation soundness.  No residual polynomial is reconstructed
or multiplied in a closed decision here.

This module was added after the user's no-build instruction.  Its source
has been reviewed; no compilation result is claimed for this extension.
-/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
open SparseRat Certificates

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def denominatorTerm : Term 6 := (![0,0,0,2,1,1], 1)

private theorem denominator_singleton : embDenPoly 1 = [denominatorTerm] := rfl

/-- Only the 64 entries of the mode-1 pivot submatrix are decided. -/
private theorem embedding_pivot : ∀ a b : Fin 8,
    embPoly 1 (pivots 1 a) b = if a = b then [denominatorTerm] else [] := by
  decide +kernel

/-- All 2,048 mode-1 pivot checks follow from the shared support certificates. -/
theorem pivot_check (i k : Fin 16) (a : Fin 8) :
    cachedCheck i (pivots 1 a) k = true := by
  unfold cachedCheck
  rw [denominator_singleton]
  exact pivot_eqCheck denominatorTerm a
    (fun b => residualPoly i (pivots 1 b) k)
    (fun b => embPoly 1 (pivots 1 a) b)
    (embedding_pivot a)
    (residual_collisionFree i (pivots 1 a) k)

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
