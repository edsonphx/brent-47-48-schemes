import Brent.Paper2.Archive.NormalizedSectionAlgebra
import Brent.Paper2.Archive.Transport.SourceReader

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

/-- The polynomial check is parameterized only by the two original
transport tensor fields, so its evaluation can reuse the certified
decoded source without repeating decompression. -/
def errorFrom (a : TransportCheck.Data) (e : Equation) : Poly :=
  let n := a.tensorNum e
  let d := a.tensorDen e
  let b := SparsePullback.bound (n++d)
  SparsePullback.mulN (NormalizedSection.scaledTensorReplay e)
    (SparsePullback.pullback N D b d)++
    neg (SparsePullback.mulN NormalizedSection.commonDen
      (SparsePullback.pullback N D b n))

def error (e : Equation) : Poly :=
  errorFrom
    (ActualTransport.SourceReader.fromReader
      (fun i => ActualTransport.TransportLineData.lineList.getD i [])) e

/-- Reconnect every optimized check to the original polynomial error
before using its soundness theorem. -/
theorem error_original (e : Equation) :
    error e =
      SparsePullback.mulN (NormalizedSection.scaledTensorReplay e) (den e)++
        neg (SparsePullback.mulN NormalizedSection.commonDen (num e)) := by
  unfold error
  rw [← ActualTransport.SourceReader.actual_eq_reader]
  rfl

theorem n_bound (e : Equation) (t : Term 6) (ht : t∈n e) (i : Fin 6) :
    t.1 i≤bounds e i :=
  SparsePullback.le_bound (List.mem_append_left _ ht) i

theorem d_bound (e : Equation) (t : Term 6) (ht : t∈d e) (i : Fin 6) :
    t.1 i≤bounds e i :=
  SparsePullback.le_bound (List.mem_append_right _ ht) i

end Brent.Paper2.Archive.SectionBinding
