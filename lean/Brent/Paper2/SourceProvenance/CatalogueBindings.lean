import Brent.Paper2.SourceProvenance.DirectCatalogueA
import Brent.Paper2.SourceProvenance.DirectCatalogueB
import Brent.Paper2.SourceProvenance.DirectCatalogueC
import Brent.Paper2.SourceProvenance.ComposedCatalogueA
import Brent.Paper2.SourceProvenance.ComposedCatalogueB
import Brent.Paper2.SourceProvenance.ComposedCatalogueC
import Brent.Paper2.SourceProvenance.ComposedCatalogueD
import Brent.Paper2.SymmetryClassification.Classification

/-! Literal upstream SMS coefficient correspondence for all seventeen
SMS-backed rank-48 presentations in the manuscript's 21-presentation
scan. The other four presentations have different source formats and
are intentionally not included in this finite type. This theorem does
not claim enumeration of the external Kauers rank-47 catalogues.

The source rational factors retain their separate denominators; the
manuscript's cyclic tables use the same integral coefficients with the
entire tensor scale absorbed into the final factor. -/
namespace Brent.Paper2.SourceProvenance
open Brent.Paper2.Early.Catalogue18

inductive SMSPresentation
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
  deriving DecidableEq, Fintype

theorem sms_presentation_count : Fintype.card SMSPresentation = 17 := by decide

def toPresentation : SMSPresentation → Brent.Paper2.SymmetryClassification.Presentation
  | .T201_balanced => .T201_balanced
  | .T201 => .T201
  | .T202 => .T202
  | .T204 => .T204
  | .accurate_262 => .accurate_262
  | .accurate => .accurate
  | .canonical => .canonical
  | .rational => .rational
  | .sparse => .sparse
  | .T204_16ALT_composed => .T204_16ALT_composed
  | .T204_24ALT_composed => .T204_24ALT_composed
  | .accurate_ALT_composed => .accurate_ALT_composed
  | .accurate_262_16ALT_composed => .accurate_262_16ALT_composed
  | .accurate_262_47ALT_composed => .accurate_262_47ALT_composed
  | .canonical_ALT_composed => .canonical_ALT_composed
  | .rational_ALT_composed => .rational_ALT_composed
  | .sparse_ALT_composed => .sparse_ALT_composed

def rawTable : SMSPresentation → Array Int
  | .T201_balanced => Brent.Paper2.Early.Catalogue18.T201_balanced.table
  | .T201 => Brent.Paper2.Early.Catalogue18.T201.table
  | .T202 => Brent.Paper2.Early.Catalogue18.T202.table
  | .T204 => Brent.Paper2.Early.Catalogue18.T204.table
  | .accurate_262 => Brent.Paper2.Early.Catalogue18.accurate_262.table
  | .accurate => Brent.Paper2.Early.Catalogue18.accurate.table
  | .canonical => Brent.Paper2.Early.Catalogue18.canonical.table
  | .rational => Brent.Paper2.Early.Catalogue18.rational.table
  | .sparse => Brent.Paper2.Early.Catalogue18.sparse.table
  | .T204_16ALT_composed => Brent.Paper2.Early.Catalogue18.T204_16ALT_composed.table
  | .T204_24ALT_composed => Brent.Paper2.Early.Catalogue18.T204_24ALT_composed.table
  | .accurate_ALT_composed => Brent.Paper2.Early.Catalogue18.accurate_ALT_composed.table
  | .accurate_262_16ALT_composed => Brent.Paper2.Early.Catalogue18.accurate_262_16ALT_composed.table
  | .accurate_262_47ALT_composed => Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed.table
  | .canonical_ALT_composed => Brent.Paper2.Early.Catalogue18.canonical_ALT_composed.table
  | .rational_ALT_composed => Brent.Paper2.Early.Catalogue18.rational_ALT_composed.table
  | .sparse_ALT_composed => Brent.Paper2.Early.Catalogue18.sparse_ALT_composed.table

def tensorScale : SMSPresentation → Rat
  | .T201_balanced => 4
  | .T201 => 4
  | .T202 => 4
  | .T204 => 4
  | .accurate_262 => 8
  | .accurate => 16
  | .canonical => 4
  | .rational => 16
  | .sparse => 4
  | .T204_16ALT_composed => 4
  | .T204_24ALT_composed => 4
  | .accurate_ALT_composed => 16
  | .accurate_262_16ALT_composed => 8
  | .accurate_262_47ALT_composed => 8
  | .canonical_ALT_composed => 4
  | .rational_ALT_composed => 16
  | .sparse_ALT_composed => 4

def coordinateIndex (s : Fin 48) (m : Fin 3) (k : Fin 16) : Nat :=
  48 * s.val + 16 * m.val + k.val

theorem coordinateIndex_lt (s : Fin 48) (m : Fin 3) (k : Fin 16) :
    coordinateIndex s m k < 2304 := by
  have hs := s.isLt
  have hm := m.isLt
  have hk := k.isLt
  unfold coordinateIndex
  omega

def sourceNumerator : SMSPresentation → Fin 48 → Fin 3 → Fin 16 → Int
  | .T201_balanced => fun s m k => packedEntry Brent.Paper2.SourceProvenance.T201_balanced.sourceRows (coordinateIndex s m k)
  | .T201 => fun s m k => packedEntry Brent.Paper2.SourceProvenance.T201.sourceRows (coordinateIndex s m k)
  | .T202 => fun s m k => packedEntry Brent.Paper2.SourceProvenance.T202.sourceRows (coordinateIndex s m k)
  | .T204 => fun s m k => packedEntry Brent.Paper2.SourceProvenance.T204.sourceRows (coordinateIndex s m k)
  | .accurate_262 => fun s m k => packedEntry Brent.Paper2.SourceProvenance.accurate_262.sourceRows (coordinateIndex s m k)
  | .accurate => fun s m k => packedEntry Brent.Paper2.SourceProvenance.accurate.sourceRows (coordinateIndex s m k)
  | .canonical => fun s m k => packedEntry Brent.Paper2.SourceProvenance.canonical.sourceRows (coordinateIndex s m k)
  | .rational => fun s m k => packedEntry Brent.Paper2.SourceProvenance.rational.sourceRows (coordinateIndex s m k)
  | .sparse => fun s m k => packedEntry Brent.Paper2.SourceProvenance.sparse.sourceRows (coordinateIndex s m k)
  | .T204_16ALT_composed => Brent.Paper2.SourceProvenance.T204_16ALT_composed.sourceNumerator
  | .T204_24ALT_composed => Brent.Paper2.SourceProvenance.T204_24ALT_composed.sourceNumerator
  | .accurate_ALT_composed => Brent.Paper2.SourceProvenance.accurate_ALT_composed.sourceNumerator
  | .accurate_262_16ALT_composed => Brent.Paper2.SourceProvenance.accurate_262_16ALT_composed.sourceNumerator
  | .accurate_262_47ALT_composed => Brent.Paper2.SourceProvenance.accurate_262_47ALT_composed.sourceNumerator
  | .canonical_ALT_composed => Brent.Paper2.SourceProvenance.canonical_ALT_composed.sourceNumerator
  | .rational_ALT_composed => Brent.Paper2.SourceProvenance.rational_ALT_composed.sourceNumerator
  | .sparse_ALT_composed => Brent.Paper2.SourceProvenance.sparse_ALT_composed.sourceNumerator

def factorDenominator : SMSPresentation → Fin 3 → Int
  | .T201_balanced => ![2, 2, 1]
  | .T201 => ![2, 2, 1]
  | .T202 => ![2, 2, 1]
  | .T204 => ![2, 2, 1]
  | .accurate_262 => ![2, 4, 1]
  | .accurate => ![1, 4, 4]
  | .canonical => ![2, 2, 1]
  | .rational => ![2, 1, 8]
  | .sparse => ![2, 2, 1]
  | .T204_16ALT_composed => Brent.Paper2.SourceProvenance.T204_16ALT_composed.factorDenominator
  | .T204_24ALT_composed => Brent.Paper2.SourceProvenance.T204_24ALT_composed.factorDenominator
  | .accurate_ALT_composed => Brent.Paper2.SourceProvenance.accurate_ALT_composed.factorDenominator
  | .accurate_262_16ALT_composed => Brent.Paper2.SourceProvenance.accurate_262_16ALT_composed.factorDenominator
  | .accurate_262_47ALT_composed => Brent.Paper2.SourceProvenance.accurate_262_47ALT_composed.factorDenominator
  | .canonical_ALT_composed => Brent.Paper2.SourceProvenance.canonical_ALT_composed.factorDenominator
  | .rational_ALT_composed => Brent.Paper2.SourceProvenance.rational_ALT_composed.factorDenominator
  | .sparse_ALT_composed => Brent.Paper2.SourceProvenance.sparse_ALT_composed.factorDenominator

def sourceDenominator : SMSPresentation → Fin 3 → Int
  | .T201_balanced => ![2, 2, 1]
  | .T201 => ![2, 2, 1]
  | .T202 => ![2, 2, 1]
  | .T204 => ![2, 2, 1]
  | .accurate_262 => ![2, 4, 1]
  | .accurate => ![1, 4, 4]
  | .canonical => ![2, 2, 1]
  | .rational => ![2, 1, 8]
  | .sparse => ![2, 2, 1]
  | .T204_16ALT_composed => Brent.Paper2.SourceProvenance.T204_16ALT_composed.sourceDenominator
  | .T204_24ALT_composed => Brent.Paper2.SourceProvenance.T204_24ALT_composed.sourceDenominator
  | .accurate_ALT_composed => Brent.Paper2.SourceProvenance.accurate_ALT_composed.sourceDenominator
  | .accurate_262_16ALT_composed => Brent.Paper2.SourceProvenance.accurate_262_16ALT_composed.sourceDenominator
  | .accurate_262_47ALT_composed => Brent.Paper2.SourceProvenance.accurate_262_47ALT_composed.sourceDenominator
  | .canonical_ALT_composed => Brent.Paper2.SourceProvenance.canonical_ALT_composed.sourceDenominator
  | .rational_ALT_composed => Brent.Paper2.SourceProvenance.rational_ALT_composed.sourceDenominator
  | .sparse_ALT_composed => Brent.Paper2.SourceProvenance.sparse_ALT_composed.sourceDenominator

theorem factorDenominator_pos (p : SMSPresentation) (m : Fin 3) :
    0 < factorDenominator p m := by
  cases p <;> fin_cases m <;> decide

theorem sourceDenominator_pos (p : SMSPresentation) (m : Fin 3) :
    0 < sourceDenominator p m := by
  cases p <;> fin_cases m <;> decide

private theorem direct_cross (rows : Array Nat) (table : Array Int)
    (h : unpackTable rows = table) (d : Int)
    (s : Fin 48) (m : Fin 3) (k : Fin 16) :
    d * packedEntry rows (coordinateIndex s m k) =
      d * table.getD (coordinateIndex s m k) 0 := by
  rw [← h, unpackTable_getD _ _ (coordinateIndex_lt s m k)]

private theorem composed_cross (rows : Array Nat) (table : Array Int)
    (h : table = unpackTable rows) (factor den num : Int)
    (s : Fin 48) (m : Fin 3) (k : Fin 16)
    (he : factor * num = den * packedEntry rows (coordinateIndex s m k)) :
    factor * num = den * table.getD (coordinateIndex s m k) 0 := by
  rw [h, unpackTable_getD _ _ (coordinateIndex_lt s m k)]
  exact he

/-- Integer cross multiplication avoids rational arithmetic in the
finite certificate checks, without discarding any denominator. -/
theorem all_integer_bindings (p : SMSPresentation)
    (s : Fin 48) (m : Fin 3) (k : Fin 16) :
    factorDenominator p m * sourceNumerator p s m k =
      sourceDenominator p m * (rawTable p).getD (coordinateIndex s m k) 0 := by
  cases p
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.T201_balanced.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.T201.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.T202.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.T204.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.accurate_262.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.accurate.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.canonical.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.rational.table_binding _ s m k
  · exact direct_cross _ _ Brent.Paper2.SourceProvenance.sparse.table_binding _ s m k
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.T204_16ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.T204_16ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.T204_24ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.T204_24ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.accurate_ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.accurate_ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.accurate_262_16ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.accurate_262_16ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.accurate_262_47ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.accurate_262_47ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.canonical_ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.canonical_ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.rational_ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.rational_ALT_composed.composition_binding s m k)
  · exact composed_cross _ _ Brent.Paper2.SourceProvenance.sparse_ALT_composed.destination_binding _ _ _ s m k
      (Brent.Paper2.SourceProvenance.sparse_ALT_composed.composition_binding s m k)

def sourceRational (p : SMSPresentation) (s : Fin 48) (m : Fin 3) (k : Fin 16) : Rat :=
  (sourceNumerator p s m k : Rat) / (sourceDenominator p m : Rat)

/-- Every original rational coefficient, in its original ordered term
and mode, agrees with the literal manuscript table after the documented
factor denominator is restored. This includes all composed ALT data. -/
theorem all_source_coefficients (p : SMSPresentation)
    (s : Fin 48) (m : Fin 3) (k : Fin 16) :
    sourceRational p s m k =
      ((rawTable p).getD (coordinateIndex s m k) 0 : Rat) /
        (factorDenominator p m : Rat) := by
  have hd : (sourceDenominator p m : Rat) ≠ 0 := by
    exact_mod_cast (ne_of_gt (sourceDenominator_pos p m))
  have hf : (factorDenominator p m : Rat) ≠ 0 := by
    exact_mod_cast (ne_of_gt (factorDenominator_pos p m))
  have he : (factorDenominator p m : Rat) * (sourceNumerator p s m k : Rat) =
      (sourceDenominator p m : Rat) *
        ((rawTable p).getD (coordinateIndex s m k) 0 : Rat) := by
    exact_mod_cast (all_integer_bindings p s m k)
  unfold sourceRational
  apply (div_eq_div_iff hd hf).2
  calc
    (sourceNumerator p s m k : Rat) * (factorDenominator p m : Rat) =
        (factorDenominator p m : Rat) * (sourceNumerator p s m k : Rat) := mul_comm _ _
    _ = (sourceDenominator p m : Rat) *
        ((rawTable p).getD (coordinateIndex s m k) 0 : Rat) := he
    _ = ((rawTable p).getD (coordinateIndex s m k) 0 : Rat) *
        (sourceDenominator p m : Rat) := mul_comm _ _

/-- The literal table just bound is the table actually used in the
four-class classification, including its direct-output transpose and
tensor-scale normalization. -/
theorem manuscript_table_binding (p : SMSPresentation) :
    Brent.Paper2.SymmetryClassification.presentationTable (toPresentation p) =
      ratCyc (cycRaw (rawTable p)) (tensorScale p) := by
  cases p <;> rfl

theorem manuscript_class (p : SMSPresentation) :
    Brent.Paper2.SymmetryClassification.classCode (toPresentation p) = 0 := by
  cases p <;> rfl

end Brent.Paper2.SourceProvenance
