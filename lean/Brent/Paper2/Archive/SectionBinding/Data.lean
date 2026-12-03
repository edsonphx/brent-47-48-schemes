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

-- The original coordinate powers are small and shared by all lifted
-- monomials. Check the exact ordered sparse lists, not just their values
-- at a point. Larger exponents retain the original general computation.
private def numeratorPowers : Fin 6 → Fin 4 → Poly :=
  ![![[(![0,0,0,0,0,0],1)],
      [(![1,2,0,0,0,0],(1/2)),(![1,1,1,0,1,0],(1/2))],
      [(![2,4,0,0,0,0],(1/4)),(![2,3,1,0,1,0],(1/2)),(![2,2,2,0,2,0],(1/4))],
      [(![3,6,0,0,0,0],(1/8)),(![3,5,1,0,1,0],(3/8)),(![3,4,2,0,2,0],(3/8)),(![3,3,3,0,3,0],(1/8))]],
    ![[(![0,0,0,0,0,0],1)],
      [(![1,1,0,0,0,0],1),(![1,2,0,0,0,0],(-1/2)),(![1,0,1,0,1,0],1),(![1,1,1,0,1,0],(-1/2))],
      [(![2,2,0,0,0,0],1),(![2,3,0,0,0,0],-1),(![2,4,0,0,0,0],(1/4)),(![2,1,1,0,1,0],2),(![2,2,1,0,1,0],-2),(![2,3,1,0,1,0],(1/2)),(![2,0,2,0,2,0],1),(![2,1,2,0,2,0],-1),(![2,2,2,0,2,0],(1/4))],
      [(![3,3,0,0,0,0],1),(![3,4,0,0,0,0],(-3/2)),(![3,5,0,0,0,0],(3/4)),(![3,6,0,0,0,0],(-1/8)),(![3,2,1,0,1,0],3),(![3,3,1,0,1,0],(-9/2)),(![3,4,1,0,1,0],(9/4)),(![3,5,1,0,1,0],(-3/8)),(![3,1,2,0,2,0],3),(![3,2,2,0,2,0],(-9/2)),(![3,3,2,0,2,0],(9/4)),(![3,4,2,0,2,0],(-3/8)),(![3,0,3,0,3,0],1),(![3,1,3,0,3,0],(-3/2)),(![3,2,3,0,3,0],(3/4)),(![3,3,3,0,3,0],(-1/8))]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,0,0,1,0,0],1)],
      [(![0,0,0,2,0,0],1)],
      [(![0,0,0,3,0,0],1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,2,0,0,0,0],(1/2)),(![0,1,1,0,1,0],(1/2))],
      [(![0,4,0,0,0,0],(1/4)),(![0,3,1,0,1,0],(1/2)),(![0,2,2,0,2,0],(1/4))],
      [(![0,6,0,0,0,0],(1/8)),(![0,5,1,0,1,0],(3/8)),(![0,4,2,0,2,0],(3/8)),(![0,3,3,0,3,0],(1/8))]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,1,0,0,0,0],1)],
      [(![0,2,0,0,0,0],1)],
      [(![0,3,0,0,0,0],1)]]]

private def denominatorPowers : Fin 6 → Fin 4 → Poly :=
  ![![[(![0,0,0,0,0,0],1)],
      [(![1,1,0,0,0,0],1),(![1,0,1,0,1,0],1),(![0,1,1,0,1,0],-1)],
      [(![2,2,0,0,0,0],1),(![2,1,1,0,1,0],2),(![1,2,1,0,1,0],-2),(![2,0,2,0,2,0],1),(![1,1,2,0,2,0],-2),(![0,2,2,0,2,0],1)],
      [(![3,3,0,0,0,0],1),(![3,2,1,0,1,0],3),(![2,3,1,0,1,0],-3),(![3,1,2,0,2,0],3),(![2,2,2,0,2,0],-6),(![1,3,2,0,2,0],3),(![3,0,3,0,3,0],1),(![2,1,3,0,3,0],-3),(![1,2,3,0,3,0],3),(![0,3,3,0,3,0],-1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![1,1,0,0,0,0],1),(![1,0,1,0,1,0],1),(![0,1,1,0,1,0],-1)],
      [(![2,2,0,0,0,0],1),(![2,1,1,0,1,0],2),(![1,2,1,0,1,0],-2),(![2,0,2,0,2,0],1),(![1,1,2,0,2,0],-2),(![0,2,2,0,2,0],1)],
      [(![3,3,0,0,0,0],1),(![3,2,1,0,1,0],3),(![2,3,1,0,1,0],-3),(![3,1,2,0,2,0],3),(![2,2,2,0,2,0],-6),(![1,3,2,0,2,0],3),(![3,0,3,0,3,0],1),(![2,1,3,0,3,0],-3),(![1,2,3,0,3,0],3),(![0,3,3,0,3,0],-1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)],
      [(![0,0,0,0,0,0],1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,0,2,0,1,0],1)],
      [(![0,0,4,0,2,0],1)],
      [(![0,0,6,0,3,0],1)]],
    ![[(![0,0,0,0,0,0],1)],
      [(![0,0,1,0,1,0],1)],
      [(![0,0,2,0,2,0],1)],
      [(![0,0,3,0,3,0],1)]]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem numerator_powers_checked : ∀ (i : Fin 6) (k : Fin 4),
    SparsePullback.power (N i) k.val = numeratorPowers i k := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem denominator_powers_checked : ∀ (i : Fin 6) (k : Fin 4),
    SparsePullback.power (D i) k.val = denominatorPowers i k := by
  decide +kernel

private def numeratorPower (i : Fin 6) (k : Nat) : Poly :=
  if h : k<4 then numeratorPowers i ⟨k,h⟩ else SparsePullback.power (N i) k

private def denominatorPower (i : Fin 6) (k : Nat) : Poly :=
  if h : k<4 then denominatorPowers i ⟨k,h⟩ else SparsePullback.power (D i) k

private theorem numerator_power_eq (i : Fin 6) (k : Nat) :
    numeratorPower i k = SparsePullback.power (N i) k := by
  by_cases h : k<4
  · simpa only [numeratorPower, dif_pos h] using (numerator_powers_checked i ⟨k,h⟩).symm
  · simp only [numeratorPower, dif_neg h]

private theorem denominator_power_eq (i : Fin 6) (k : Nat) :
    denominatorPower i k = SparsePullback.power (D i) k := by
  by_cases h : k<4
  · simpa only [denominatorPower, dif_pos h] using (denominator_powers_checked i ⟨k,h⟩).symm
  · simp only [denominatorPower, dif_neg h]

private def liftTermReplay (b : Fin 6 → Nat) (t : Term 6) : Poly :=
  SparsePullback.mulN (SparsePullback.scalar t.2) (SparsePullback.prodFin fun i =>
    SparsePullback.mulN (numeratorPower i (t.1 i))
      (denominatorPower i (b i-t.1 i)))

private theorem liftTermReplay_eq (b : Fin 6 → Nat) (t : Term 6) :
    liftTermReplay b t = SparsePullback.liftTerm N D b t := by
  simp only [liftTermReplay, SparsePullback.liftTerm, numerator_power_eq,
    denominator_power_eq]

private def pullbackReplay (b : Fin 6 → Nat) (p : Poly) : Poly :=
  SparsePullback.normal (sums (p.map (liftTermReplay b)))

private theorem pullbackReplay_eq (b : Fin 6 → Nat) (p : Poly) :
    pullbackReplay b p = SparsePullback.pullback N D b p := by
  have h : liftTermReplay b = SparsePullback.liftTerm N D b :=
    funext (liftTermReplay_eq b)
  simp only [pullbackReplay, SparsePullback.pullback, h]

/-- The polynomial check is parameterized only by the two original
transport tensor fields, so its evaluation can reuse the certified
decoded source without repeating decompression. -/
def errorFrom (a : TransportCheck.Data) (e : Equation) : Poly :=
  let n := a.tensorNum e
  let d := a.tensorDen e
  let b := SparsePullback.bound (n++d)
  SparsePullback.mulN (NormalizedSection.scaledTensorReplay e)
    (pullbackReplay b d)++
    neg (SparsePullback.mulN NormalizedSection.commonDen
      (pullbackReplay b n))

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
  simp only [errorFrom, pullbackReplay_eq] <;> rfl

theorem n_bound (e : Equation) (t : Term 6) (ht : t∈n e) (i : Fin 6) :
    t.1 i≤bounds e i :=
  SparsePullback.le_bound (List.mem_append_left _ ht) i

theorem d_bound (e : Equation) (t : Term 6) (ht : t∈d e) (i : Fin 6) :
    t.1 i≤bounds e i :=
  SparsePullback.le_bound (List.mem_append_right _ ht) i

end Brent.Paper2.Archive.SectionBinding
