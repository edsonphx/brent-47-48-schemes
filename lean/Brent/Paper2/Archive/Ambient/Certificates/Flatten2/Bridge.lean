import Brent.Paper2.Archive.Ambient.Certificates.Flatten2.Check
import Brent.Paper2.Archive.Ambient.Certificates.Residual

/-! A representation-preserving mode-2 checker.

The shared residual certificates bind explicit sparse lists to `residual` by
equality, not merely by polynomial denotation. Cached-key arithmetic is also
proved equal to the original list operations. Consequently the bridge below
preserves the original Boolean result without any completeness assumption for
`eqCheck` (whose monomial key is not globally injective).

Putting the embedding entry first in `mulEq` is intentional: its empty-list
branch eliminates a zero column before the residual witness is evaluated.
The mode-2 embedding has 44 nonzero entries among its 128 entries. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat SparsePullback
open scoped AmbientChart BigOperators

/-- Exact Boolean compatibility, including the original normalization behavior. -/
theorem flatten2Check_eq (i j k : Fin 16) :
    flatten2Check i j k = flattenCheck 2 i j k := by
  unfold flatten2Check flatten2Poly
  simp only [eqCheckEq_eq, mulEq_eq, normalEq_eq,
    ← residual_eq, ← emb_eq, ← embDen_eq]
  rfl

/-- The 2,048 pivot-coordinate identities already follow at the polynomial
denotation level, independently of all closed flattening checks. This theorem
is deliberately separate from the Boolean bridge: denotation equality alone
does not imply that the original sparse Boolean checker returns `true`. -/
theorem flatten2_pivot_denote (i j : Fin 16) (a : Fin 8) :
    denote (flatten2 i j (pivots 2 a)) =
      denote (embDen 2) * denote (residual i j (pivots 2 a)) := by
  simp only [flatten2, denote_normal, denote_sumFin, denote_mulP]
  simp_rw [pivot_identity, ite_mul, zero_mul]
  simp

end Brent.Paper2.Archive.AmbientChart.Certificates
