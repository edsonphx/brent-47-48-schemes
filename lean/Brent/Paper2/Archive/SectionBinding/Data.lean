import Brent.Paper2.Archive.NormalizedSectionAlgebra
import Brent.Paper2.Archive.Transport.Data

/-! The actual normalized five-base section is checked against the
actual six-base transport tensor, through the original coordinate map.
Both target numerator and denominator use the same homogenizing factor. -/
namespace Brent.Paper2.Archive.SectionBinding
open SparseRat TransportCheck
open scoped BigOperators

def N (i : Fin 6) : Poly := NormalizedSection.num (NormalizedSection.coordinate i)
def D (i : Fin 6) : Poly := NormalizedSection.den (NormalizedSection.coordinate i)

def n (e : Equation) : Poly := ActualTransport.actual.tensorNum e
def d (e : Equation) : Poly := ActualTransport.actual.tensorDen e
def bounds (e : Equation) : Fin 6 → Nat := SparsePullback.bound (n e++d e)
def num (e : Equation) : Poly := SparsePullback.pullback N D (bounds e) (n e)
def den (e : Equation) : Poly := SparsePullback.pullback N D (bounds e) (d e)

def error (e : Equation) : Poly :=
  SparsePullback.mulN (NormalizedSection.scaledTensorReplay e) (den e)++
    neg (SparsePullback.mulN NormalizedSection.commonDen (num e))

theorem n_bound (e : Equation) (t : Term 6) (ht : t∈n e) (i : Fin 6) :
    t.1 i≤bounds e i :=
  SparsePullback.le_bound (List.mem_append_left _ ht) i

theorem d_bound (e : Equation) (t : Term 6) (ht : t∈d e) (i : Fin 6) :
    t.1 i≤bounds e i :=
  SparsePullback.le_bound (List.mem_append_right _ ht) i

end Brent.Paper2.Archive.SectionBinding
