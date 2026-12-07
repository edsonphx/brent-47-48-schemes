import Brent.Paper2.SourceProvenance.OriginalDPS48
import Brent.Paper2.SourceProvenance.ArchivedScan
import Brent.Paper2.SourceProvenance.ArchivedLwh

/-! All 21 manuscript presentations are covered by explicit source tables.
The 17 SMS inputs use the independently recovered upstream literals and
checked compositions. The remaining four use the recovered original
scan or Laurent arrays. The NPZ aliases used here are exact ordered table
identities, independently confirmed in the archive receipt. This is not a
claim about unseen upstream publisher files or the rank-47 census. -/
namespace Brent.Paper2.SourceProvenance.Archived
open Brent.Paper2.Early.Catalogue18 Brent.Paper2.SymmetryClassification

def table : Presentation → Array Int
  | .T201_balanced => Brent.Paper2.SourceProvenance.T201_balanced.sourceTable
  | .T201 => Brent.Paper2.SourceProvenance.T201.sourceTable
  | .T202 => Brent.Paper2.SourceProvenance.T202.sourceTable
  | .T204 => Brent.Paper2.SourceProvenance.T204.sourceTable
  | .accurate_262 => Brent.Paper2.SourceProvenance.accurate_262.sourceTable
  | .accurate => Brent.Paper2.SourceProvenance.accurate.sourceTable
  | .canonical => Brent.Paper2.SourceProvenance.canonical.sourceTable
  | .rational => Brent.Paper2.SourceProvenance.rational.sourceTable
  | .sparse => Brent.Paper2.SourceProvenance.sparse.sourceTable
  | .T204_16ALT_composed => Brent.Paper2.SourceProvenance.T204.sourceTable
  | .T204_24ALT_composed => Brent.Paper2.SourceProvenance.T204.sourceTable
  | .accurate_ALT_composed => Brent.Paper2.SourceProvenance.accurate.sourceTable
  | .accurate_262_16ALT_composed => Brent.Paper2.SourceProvenance.accurate_262.sourceTable
  | .accurate_262_47ALT_composed => Brent.Paper2.SourceProvenance.accurate_262.sourceTable
  | .canonical_ALT_composed => Brent.Paper2.SourceProvenance.canonical.sourceTable
  | .rational_ALT_composed => Brent.Paper2.SourceProvenance.rational.sourceTable
  | .sparse_ALT_composed => Brent.Paper2.SourceProvenance.sparse.sourceTable
  | .Moran_Schwartz_Yuan => Brent.Paper2.SourceProvenance.Archived.MoranSchwartzYuan.sourceTable
  | .LwhOne => Brent.Paper2.SourceProvenance.Archived.LwhOne.sourceTable
  | .AgarwalTwo => Brent.Paper2.SourceProvenance.Archived.AgarwalTwo.sourceTable
  | .AgarwalReplacement => Brent.Paper2.SourceProvenance.Archived.AgarwalReplacement.sourceTable

def scale : Presentation → Rat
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
  | .Moran_Schwartz_Yuan => 32
  | .LwhOne => 512
  | .AgarwalTwo => 128
  | .AgarwalReplacement => 1024

theorem all_manuscript_tables (p : Presentation) :
    presentationTable p = ratCyc (cycRaw (table p)) (scale p) := by
  cases p
  · exact congrArg (fun t => ratCyc (cycRaw t) (4 : Rat)) Brent.Paper2.SourceProvenance.T201_balanced.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (4 : Rat)) Brent.Paper2.SourceProvenance.T201.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (4 : Rat)) Brent.Paper2.SourceProvenance.T202.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (4 : Rat)) Brent.Paper2.SourceProvenance.T204.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (8 : Rat)) Brent.Paper2.SourceProvenance.accurate_262.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (16 : Rat)) Brent.Paper2.SourceProvenance.accurate.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (4 : Rat)) Brent.Paper2.SourceProvenance.canonical.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (16 : Rat)) Brent.Paper2.SourceProvenance.rational.table_binding.symm
  · exact congrArg (fun t => ratCyc (cycRaw t) (4 : Rat)) Brent.Paper2.SourceProvenance.sparse.table_binding.symm
  · apply congrArg (fun t => ratCyc (cycRaw t) (4 : Rat))
    exact Brent.Paper2.SourceProvenance.T204_16ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.T204.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (4 : Rat))
    exact Brent.Paper2.SourceProvenance.T204_24ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.T204.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (16 : Rat))
    exact Brent.Paper2.SourceProvenance.accurate_ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.accurate.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (8 : Rat))
    exact Brent.Paper2.SourceProvenance.accurate_262_16ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.accurate_262.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (8 : Rat))
    exact Brent.Paper2.SourceProvenance.accurate_262_47ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.accurate_262.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (4 : Rat))
    exact Brent.Paper2.SourceProvenance.canonical_ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.canonical.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (16 : Rat))
    exact Brent.Paper2.SourceProvenance.rational_ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.rational.packed_binding.symm)
  · apply congrArg (fun t => ratCyc (cycRaw t) (4 : Rat))
    exact Brent.Paper2.SourceProvenance.sparse_ALT_composed.destination_binding.trans
      (congrArg unpackTable Brent.Paper2.SourceProvenance.sparse.packed_binding.symm)
  · exact congrArg (fun t => ratCyc (cycRaw t) (32 : Rat)) Brent.Paper2.SourceProvenance.Archived.MoranSchwartzYuan.table_binding
  · exact congrArg (fun t => ratCyc (cycRaw t) (512 : Rat)) Brent.Paper2.SourceProvenance.Archived.LwhOne.table_binding
  · exact congrArg (fun t => ratCyc (cycRaw t) (128 : Rat)) Brent.Paper2.SourceProvenance.Archived.AgarwalTwo.table_binding
  · exact congrArg (fun t => ratCyc (cycRaw t) (1024 : Rat)) Brent.Paper2.SourceProvenance.Archived.AgarwalReplacement.table_binding

/-- Transfer the actual four-class theorem to the recovered inputs. -/
theorem recovered_four_class_classification (p q : Presentation) :
    FullEquivalent (ratCyc (cycRaw (table p)) (scale p))
      (ratCyc (cycRaw (table q)) (scale q)) ↔ classCode p = classCode q := by
  rw [← all_manuscript_tables p, ← all_manuscript_tables q]
  exact four_class_classification p q

end Brent.Paper2.SourceProvenance.Archived
