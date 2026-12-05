import Brent.Paper2.Archive.Ambient.Residual

/-! The 2,048 mode-1 pivot identities at polynomial denotation level.

This proof never expands a residual polynomial.  It records the structural
half of the mode-1 theorem independently of the literal Boolean certificates.
No converse of `eq_of_check` is asserted or used.
-/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat SparsePullback
open scoped AmbientChart BigOperators

theorem flatten1_pivot_identity (i k : Fin 16) (b : Fin 8) :
    denote (embDen 1 * residual i (pivots 1 b) k) =
      denote (flatten1 i (pivots 1 b) k) := by
  simp [flatten1, denote_sumFin, pivot_identity]

end Brent.Paper2.Archive.AmbientChart
