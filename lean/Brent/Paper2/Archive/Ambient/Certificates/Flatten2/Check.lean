import Brent.Paper2.Archive.Ambient.Certificates.Arithmetic
import Brent.Paper2.Archive.Ambient.Certificates.Data
import Brent.Paper2.Archive.Ambient.Certificates.ResidualData

/-! Literal-only mode-2 checker. Source bindings are imported by `Bridge`,
after the independently compiled leaf checks, so these computations do not
depend on the archive transport/parser certificate chain.

The embedding is the left operand of `mulEq`: its empty-list branch skips
zero columns without evaluating the associated residual witness. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat

def flatten2Poly (i j k : Fin 16) : S :=
  normalEq (sumFin fun a : Fin 8 =>
    mulEq (embPoly 2 k a) (residualPoly i j (pivots 2 a)))

def flatten2Check (i j k : Fin 16) : Bool :=
  eqCheckEq (mulEq (embDenPoly 2) (residualPoly i j k))
    (flatten2Poly i j k)

end Brent.Paper2.Archive.AmbientChart.Certificates
