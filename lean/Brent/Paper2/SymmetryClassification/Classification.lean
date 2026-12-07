import Brent.Paper2.SymmetryClassification.CatalogueTransport
import Brent.Paper2.SymmetryClassification.Trace.Dps
import Brent.Paper2.SymmetryClassification.Trace.LwhOne
import Brent.Paper2.SymmetryClassification.Trace.AgarwalTwo
import Brent.Paper2.SymmetryClassification.Trace.AgarwalReplacement

/-! Exactly the manuscript's 21 stored scan presentations.
Chart membership remains a separate theorem. -/
namespace Brent.Paper2.SymmetryClassification
open Brent.Paper2.Early.Catalogue18

inductive Presentation
  | T201_balanced
  | T201
  | T202
  | T204
  | accurate_262
  | accurate
  | canonical
  | rational
  | sparse
  | T204_16ALT_composed
  | T204_24ALT_composed
  | accurate_ALT_composed
  | accurate_262_16ALT_composed
  | accurate_262_47ALT_composed
  | canonical_ALT_composed
  | rational_ALT_composed
  | sparse_ALT_composed
  | Moran_Schwartz_Yuan
  | LwhOne
  | AgarwalTwo
  | AgarwalReplacement
  deriving DecidableEq, Fintype

def presentationTable : Presentation → CyclicTable
  | .T201_balanced => ratCyc (cycRaw T201_balanced.table) 4
  | .T201 => ratCyc (cycRaw T201.table) 4
  | .T202 => ratCyc (cycRaw T202.table) 4
  | .T204 => ratCyc (cycRaw T204.table) 4
  | .accurate_262 => ratCyc (cycRaw accurate_262.table) 8
  | .accurate => ratCyc (cycRaw accurate.table) 16
  | .canonical => ratCyc (cycRaw canonical.table) 4
  | .rational => ratCyc (cycRaw rational.table) 16
  | .sparse => ratCyc (cycRaw sparse.table) 4
  | .T204_16ALT_composed => ratCyc (cycRaw T204_16ALT_composed.table) 4
  | .T204_24ALT_composed => ratCyc (cycRaw T204_24ALT_composed.table) 4
  | .accurate_ALT_composed => ratCyc (cycRaw accurate_ALT_composed.table) 16
  | .accurate_262_16ALT_composed => ratCyc (cycRaw accurate_262_16ALT_composed.table) 8
  | .accurate_262_47ALT_composed => ratCyc (cycRaw accurate_262_47ALT_composed.table) 8
  | .canonical_ALT_composed => ratCyc (cycRaw canonical_ALT_composed.table) 4
  | .rational_ALT_composed => ratCyc (cycRaw rational_ALT_composed.table) 16
  | .sparse_ALT_composed => ratCyc (cycRaw sparse_ALT_composed.table) 4
  | .Moran_Schwartz_Yuan => ratCyc (cycRaw Moran_Schwartz_Yuan.table) 32
  | .LwhOne => ratCyc (cycRaw LwhOne.table) 512
  | .AgarwalTwo => ratCyc (cycRaw AgarwalTwo.table) 128
  | .AgarwalReplacement => ratCyc (cycRaw AgarwalReplacement.table) 1024

def classCode : Presentation → Fin 4
  | .T201_balanced => 0
  | .T201 => 0
  | .T202 => 0
  | .T204 => 0
  | .accurate_262 => 0
  | .accurate => 0
  | .canonical => 0
  | .rational => 0
  | .sparse => 0
  | .T204_16ALT_composed => 0
  | .T204_24ALT_composed => 0
  | .accurate_ALT_composed => 0
  | .accurate_262_16ALT_composed => 0
  | .accurate_262_47ALT_composed => 0
  | .canonical_ALT_composed => 0
  | .rational_ALT_composed => 0
  | .sparse_ALT_composed => 0
  | .Moran_Schwartz_Yuan => 0
  | .LwhOne => 1
  | .AgarwalTwo => 2
  | .AgarwalReplacement => 3

def representative : Fin 4 → CyclicTable :=
  ![ratCyc (cycRaw dps48Table) 16,
    ratCyc (cycRaw LwhOne.table) 512,
    ratCyc (cycRaw AgarwalTwo.table) 128,
    ratCyc (cycRaw AgarwalReplacement.table) 1024]

def traceCode : Fin 4 → Rat := ![2,4,8,17]

theorem traceCode_injective : Function.Injective traceCode := by decide

theorem representative_hasB (k : Fin 4) :
    HasB (representative k) (traceCode k) := by
  fin_cases k
  · exact Dps.original_trace_max
  · exact LwhOne.trace_max
  · exact AgarwalTwo.trace_max
  · exact AgarwalReplacement.trace_max

theorem presentation_toRep (p : Presentation) :
    FullEquivalent (representative (classCode p)) (presentationTable p) := by
  cases p
  · exact FullEquivalent.gauge equivalent_T201_balanced
  · exact FullEquivalent.gauge equivalent_T201
  · exact FullEquivalent.gauge equivalent_T202
  · exact FullEquivalent.gauge equivalent_T204
  · exact FullEquivalent.gauge equivalent_accurate_262
  · exact FullEquivalent.gauge equivalent_accurate
  · exact FullEquivalent.gauge equivalent_canonical
  · exact FullEquivalent.gauge equivalent_rational
  · exact FullEquivalent.gauge equivalent_sparse
  · exact FullEquivalent.gauge equivalent_T204_16ALT_composed
  · exact FullEquivalent.gauge equivalent_T204_24ALT_composed
  · exact FullEquivalent.gauge equivalent_accurate_ALT_composed
  · exact FullEquivalent.gauge equivalent_accurate_262_16ALT_composed
  · exact FullEquivalent.gauge equivalent_accurate_262_47ALT_composed
  · exact FullEquivalent.gauge equivalent_canonical_ALT_composed
  · exact FullEquivalent.gauge equivalent_rational_ALT_composed
  · exact FullEquivalent.gauge equivalent_sparse_ALT_composed
  · exact FullEquivalent.gauge equivalent_Moran_Schwartz_Yuan
  · exact FullEquivalent.refl _
  · exact FullEquivalent.refl _
  · exact FullEquivalent.refl _

theorem presentation_hasB (p : Presentation) :
    HasB (presentationTable p) (traceCode (classCode p)) :=
  (presentation_toRep p).hasB (representative_hasB _)

/-- Explicit gauges establish membership, and distinct actual
symmetry invariants exclude equivalence across different classes. -/
theorem four_class_classification (p q : Presentation) :
    FullEquivalent (presentationTable p) (presentationTable q) ↔
      classCode p = classCode q := by
  constructor
  · intro he
    apply traceCode_injective
    exact ((he.hasB (presentation_hasB p)).unique (presentation_hasB q))
  · intro he
    have hp := presentation_toRep p
    have hq := presentation_toRep q
    rw [← he] at hq
    exact FullEquivalent.trans (FullEquivalent.symm hp) hq

theorem presentation_count : Fintype.card Presentation = 21 := by decide

theorem class_sizes :
    ∀ k : Fin 4, Fintype.card {p : Presentation // classCode p = k} =
      (![18,1,1,1] : Fin 4 → Nat) k := by
  intro k
  fin_cases k <;> decide

end Brent.Paper2.SymmetryClassification
