import Brent.Paper2.Archive.Ambient.Certificates.ResidualData
import Brent.Paper2.Archive.Ambient.Certificates.Data

/-! The mode-0 computational leaves depend only on literal polynomial data
and exact cached-key arithmetic. The expensive source-binding proof is
imported once, by `Flatten0.Certificate`, at the final theorem assembly. -/
namespace Brent.Paper2.Archive.AmbientChart.Certificates
open SparseRat SparsePullback
open scoped AmbientChart

/-- The original mode-0 computation with already certified residual lists
and the exactly equal cached-key arithmetic. Zero embedding entries are
discarded by `mulEq` before inspecting their residual argument. -/
def flatten0Certificate (i j k : Fin 16) : Bool :=
  eqCheckEq (mulEq (embDenPoly 0) (residualPoly i j k))
    (normalEq (sumFin fun a : Fin 8 =>
      mulEq (embPoly 0 i a) (residualPoly (pivots 0 a) j k)))

end Brent.Paper2.Archive.AmbientChart.Certificates
