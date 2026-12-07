import Brent.Paper2.Archive.Ambient.Certificates.Residual
import Brent.Paper2.Archive.Ambient.Flatten0.Check

/-! Mode-0 verification over shared, exact sparse-list witnesses.

`residual_eq`, `emb_eq`, and `embDen_eq` identify the lists themselves.
Consequently the bridge below preserves the original Boolean checker,
including its stable ordering and coefficient aggregation. Polynomial
denotation equality alone is deliberately not used as a Boolean bridge.
-/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat SparsePullback
open scoped AmbientChart BigOperators

/-- Exact equality of the old and new Boolean programs, not only of the
polynomials that those programs denote. -/
theorem flatten0Certificate_eq (i j k : Fin 16) :
    flatten0Certificate i j k = flattenCheck 0 i j k := by
  simp only [flatten0Certificate, eqCheckEq_eq, mulEq_eq, normalEq_eq,
    ← embDen_eq, ← emb_eq, ← residual_eq] <;> rfl

/-- At each of the eight pivot rows, the polynomial identity follows
structurally for every residual. This does not assert completeness of the
original sparse Boolean checker, whose packed keys can collide on arbitrary
unbounded exponent vectors. `Flatten0.Pivot` supplies the corresponding
Boolean theorem under the certified collision-free support condition. -/
theorem flatten0_pivot_denote (a : Fin 8) (j k : Fin 16) :
    denote (flatten0 (pivots 0 a) j k) =
      denote (embDen 0) * denote (residual (pivots 0 a) j k) := by
  classical
  simp only [flatten0, denote_normal, denote_sumFin, denote_mulP, pivot_identity]
  simp [ite_mul]

end Brent.Paper2.Archive.AmbientChart.Certificates
