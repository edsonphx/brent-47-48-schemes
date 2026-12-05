import Brent.Paper2.Archive.Ambient.Certificates.Residual
import Brent.Paper2.Archive.Ambient.Flatten1.Check

/-! Mode-1 checks consume the shared, exactly certified residual lists.

`original_eq` is an equality of the original Boolean computation.  It uses
the list equality `residual_eq`, rather than trying to reverse soundness of
the polynomial-denotation checker.  The original `flattenCheck` and all of
its mathematical inputs are left unchanged.
-/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
open SparseRat SparsePullback Certificates
open scoped AmbientChart

set_option Elab.async false

theorem original_eq (i j k : Fin 16) :
    flattenCheck 1 i j k = cachedCheck i j k := by
  change eqCheck (embDen 1 * residual i j k)
    (normal (sumFin fun a : Fin 8 =>
      emb 1 j a * residual i (pivots 1 a) k)) = _
  simp only [cachedCheck, eqCheckEq_eq, normalEq_eq, mulEq_eq,
    residual_eq, embDen_eq, emb_eq]

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
