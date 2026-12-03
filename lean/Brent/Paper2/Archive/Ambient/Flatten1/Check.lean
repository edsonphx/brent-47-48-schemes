import Brent.Paper2.Archive.Ambient.Certificates.ResidualData
import Brent.Paper2.Archive.Ambient.Certificates.Data
import Brent.Paper2.Archive.KernelReflexivity
import Mathlib.Tactic.FinCases

/-! The closed mode-1 checker depends only on polynomial literals and exact
arithmetic.  It does not import the original residual or transport archive
binding.  `Interface` attaches those source certificates once, when the public
theorem is assembled.
-/
namespace Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
open SparseRat Certificates

def cachedCheck (i j k : Fin 16) : Bool :=
  eqCheckEq (mulEq (embDenPoly 1) (residualPoly i j k))
    (normalEq (sumFin fun a : Fin 8 =>
      mulEq (embPoly 1 j a) (residualPoly i (pivots 1 a) k)))

end Brent.Paper2.Archive.AmbientChart.Flatten1Certificate
