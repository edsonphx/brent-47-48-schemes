import Brent.Paper2.Archive.Ambient.ForwardLift
import Brent.Paper2.Archive.NormalizedSection

/-! The original 384 integer core coordinates of core-358-Q.json.
All moving-chart coefficients below are computed by evaluating the
actual polynomial formulas at the mark, rather than introducing
another unrelated constant point. -/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat TransportCheck
open scoped AmbientChart BigOperators

def rawCore : Array Int :=
  ("8A9888689A87888889A868798886889888A88A7888898878888888969887888888788999889A8888668A889A98A88878689888887889888AA7888998AA888876988986A88A98687888A8687678A98888887A69878888889888AA88988869899788AA8A9888888A78888968886A88A87A98A98A88889888888A78A888768968A88788A88988888A98A8888898A889698788988AA88888A87898888989A89868847889A88A898889888898888888888898966A8997889A8A888A88A87A98888888".toList.map fun x =>
    (Int.ofNat (if x.toNat<65 then x.toNat-48 else x.toNat-65+10))-8).toArray

def coreMark (q : Fin 16) (m : Fin 3) (i : Fin 8) : Rat :=
  rawCore.getD (24*q.val+8*m.val+i.val) 0

def fractionMark (n d : Poly) : Rat := mark n/mark d

def vMark (m : Fin 3) (i : Fin 16) (j : Fin 8) : Rat :=
  fractionMark (emb m i j) (embDen m)

def oMark (q : Fin 32) (m : Fin 3) (i : Fin 16) : Rat :=
  fractionMark (outer q m i) (outDen m)

def coreAt (s : Fin 48) : Option (Fin 16) :=
  (List.ofFn fun q : Fin 16 => q).find? (fun q => coreLabels q=s)
def exteriorAt (s : Fin 48) : Fin 32 :=
  ((List.ofFn fun q : Fin 32 => q).find? (fun q => exteriorLabels q=s)).getD 0

def sparseMark (s : Fin 48) (m : Fin 3) (i : Fin 16) : Rat :=
  match coreAt s with
  | some q => mappedCore vMark coreMark q m i
  | none => oMark (exteriorAt s) m i

theorem coreAt_label : ∀ q : Fin 16, coreAt (coreLabels q)=some q := by decide
theorem exteriorAt_label : ∀ q : Fin 32,
    coreAt (exteriorLabels q)=none ∧ exteriorAt (exteriorLabels q)=q := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem mark_section_factored : ∀ q : Fin 16, ∀ m : Fin 3, ∀ i : Fin 8,
    let f := NormalizedSection.factor q m i
    coreMark q m i =
      f.scalar*NormalizedSection.factorMarks f.numerator /
        NormalizedSection.factorMarks f.denominator := by decide +kernel

theorem mark_section : ∀ q : Fin 16, ∀ m : Fin 3, ∀ i : Fin 8,
    coreMark q m i =
      fractionMark (NormalizedSection.num (NormalizedSection.factor q m i))
        (NormalizedSection.den (NormalizedSection.factor q m i)) := by
  intro q m i
  unfold fractionMark
  rw [NormalizedSection.num_mark, NormalizedSection.den_mark]
  exact mark_section_factored q m i

-- The existing parser certificate evaluates the same polynomial at the
-- all-one mark by multiplying factor values instead of expanding products.
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem mark_tensor_factored : ∀ e : Equation,
    coreAggregate coreMark e =
      ActualTransport.ParserMarkedCertificate.numeratorMark
        (267+(ActualTransport.encode e).val) /
      ActualTransport.ParserMarkedCertificate.denominatorMark
        (267+(ActualTransport.encode e).val) := by decide +kernel

theorem mark_tensor : ∀ e : Equation,
    coreAggregate coreMark e =
      fractionMark (ActualTransport.actual.tensorNum e)
        (ActualTransport.actual.tensorDen e) := by
  intro e
  change coreAggregate coreMark e =
    mark (ActualTransport.numerator (ActualTransport.tfrac e)) /
      mark (ActualTransport.denominatorPoly (ActualTransport.tfrac e))
  have hs := ActualTransport.ParserMarkEvaluation.tensorFraction_source
    (ActualTransport.encode e)
  change ActualTransport.tfrac e =
    ActualTransport.ParserMarkedCertificate.sourceFraction
      (267+(ActualTransport.encode e).val) at hs
  rw [hs]
  simp only [ActualTransport.numerator, ActualTransport.denominatorPoly,
    ActualTransport.ParserMarkEvaluation.mark_expand, one_mul]
  exact mark_tensor_factored e

theorem sparse_core (q : Fin 16) (m : Fin 3) (i : Fin 16) :
    sparseMark (coreLabels q) m i=mappedCore vMark coreMark q m i := by
  simp [sparseMark,coreAt_label]

theorem sparse_outer (q : Fin 32) (m : Fin 3) (i : Fin 16) :
    sparseMark (exteriorLabels q) m i=oMark q m i := by
  simp [sparseMark,(exteriorAt_label q).1,(exteriorAt_label q).2]

end Brent.Paper2.Archive.AmbientChart
