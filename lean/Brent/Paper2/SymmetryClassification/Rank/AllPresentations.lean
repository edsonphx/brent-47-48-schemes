import Brent.Paper2.SymmetryClassification.Classification
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.T201_balanced.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.T201.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.T202.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.T204.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.accurate_262.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.accurate.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.canonical.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.rational.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.sparse.Checks
import Brent.Paper2.SymmetryClassification.Rank.CatalogueCert.Moran_Schwartz_Yuan.Checks
import Brent.Paper2.SymmetryClassification.Rank.LwhOne.OrbitRank
import Brent.Paper2.SymmetryClassification.Rank.AgarwalTwo.OrbitRank
import Brent.Paper2.SymmetryClassification.Rank.AgarwalReplacement.OrbitRank

/-! Exhaustive actual Jacobian and orbit ranks on the exact 21-presentation
classification domain. Alias branches use existing literal table equalities.
The three singleton classes use their independent exact integer kernels. -/
namespace Brent.Paper2.SymmetryClassification
open Brent.Paper2.Early.Catalogue18 Brent.Paper2.Orbit Brent.Paper2.BinaryScheme

def presentationRaw : Presentation → Array Int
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
  | .Moran_Schwartz_Yuan => Brent.Paper2.Early.Catalogue18.Moran_Schwartz_Yuan.table
  | .LwhOne => Brent.Paper2.SymmetryClassification.LwhOne.table
  | .AgarwalTwo => Brent.Paper2.SymmetryClassification.AgarwalTwo.table
  | .AgarwalReplacement => Brent.Paper2.SymmetryClassification.AgarwalReplacement.table

def presentationScale (K : Type*) [Field K] : Presentation → K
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

def actualPresentation (K : Type*) [Field K] (p : Presentation) : Decomposition K Vertex Term48 :=
  Rank.normalPoint K (ofTable (presentationRaw p)) (presentationScale K p)

theorem presentation_cyclic_binding (p : Presentation) :
    cyc (actualPresentation Rat p) = presentationTable p := by
  cases p <;> simp only [actualPresentation, presentationRaw, presentationScale,
    Rank.normalPoint_eq_normalized, normalized, cyc_fromCyc, presentationTable]


theorem all_jac_rank_rat (p : Presentation) :
    FieldAction.jacRank (actualPresentation Rat p) = 2153 := by
  cases p
  · exact Rank.CatalogueCert.T201_balanced.jac_rank_rat
  · exact Rank.CatalogueCert.T201.jac_rank_rat
  · exact Rank.CatalogueCert.T202.jac_rank_rat
  · exact Rank.CatalogueCert.T204.jac_rank_rat
  · exact Rank.CatalogueCert.accurate_262.jac_rank_rat
  · exact Rank.CatalogueCert.accurate.jac_rank_rat
  · exact Rank.CatalogueCert.canonical.jac_rank_rat
  · exact Rank.CatalogueCert.rational.jac_rank_rat
  · exact Rank.CatalogueCert.sparse.jac_rank_rat
  · exact Rank.CatalogueCert.T204.jac_rank_rat
  · exact Rank.CatalogueCert.T204.jac_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate.jac_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_16ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.jac_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.jac_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.canonical_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.canonical.jac_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.rational_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.rational.jac_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.sparse_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.sparse.jac_rank_rat
  · exact Rank.CatalogueCert.Moran_Schwartz_Yuan.jac_rank_rat
  · have h := Rank.LwhOne.actual_rank_rat
    rw [Rank.LwhOne.raw_table_binding] at h
    exact h
  · have h := Rank.AgarwalTwo.actual_rank_rat
    rw [Rank.AgarwalTwo.raw_table_binding] at h
    exact h
  · have h := Rank.AgarwalReplacement.actual_rank_rat
    rw [Rank.AgarwalReplacement.raw_table_binding] at h
    exact h

theorem all_jac_rank_mod3 (p : Presentation) :
    FieldAction.jacRank (actualPresentation (ZMod 3) p) = 2153 := by
  cases p
  · exact Rank.CatalogueCert.T201_balanced.jac_rank_mod3
  · exact Rank.CatalogueCert.T201.jac_rank_mod3
  · exact Rank.CatalogueCert.T202.jac_rank_mod3
  · exact Rank.CatalogueCert.T204.jac_rank_mod3
  · exact Rank.CatalogueCert.accurate_262.jac_rank_mod3
  · exact Rank.CatalogueCert.accurate.jac_rank_mod3
  · exact Rank.CatalogueCert.canonical.jac_rank_mod3
  · exact Rank.CatalogueCert.rational.jac_rank_mod3
  · exact Rank.CatalogueCert.sparse.jac_rank_mod3
  · exact Rank.CatalogueCert.T204.jac_rank_mod3
  · exact Rank.CatalogueCert.T204.jac_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate.jac_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_16ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.jac_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.jac_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.canonical_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.canonical.jac_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.rational_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.rational.jac_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.sparse_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.sparse.jac_rank_mod3
  · exact Rank.CatalogueCert.Moran_Schwartz_Yuan.jac_rank_mod3
  · have h := Rank.LwhOne.actual_rank_mod3
    rw [Rank.LwhOne.raw_table_binding] at h
    exact h
  · have h := Rank.AgarwalTwo.actual_rank_mod3
    rw [Rank.AgarwalTwo.raw_table_binding] at h
    exact h
  · have h := Rank.AgarwalReplacement.actual_rank_mod3
    rw [Rank.AgarwalReplacement.raw_table_binding] at h
    exact h

theorem all_orbit_rank_rat (p : Presentation) :
    Module.finrank Rat (LinearMap.range
      (orbitDifferential (actualPresentation Rat p))) = 141 := by
  cases p
  · exact Rank.CatalogueCert.T201_balanced.orbit_rank_rat
  · exact Rank.CatalogueCert.T201.orbit_rank_rat
  · exact Rank.CatalogueCert.T202.orbit_rank_rat
  · exact Rank.CatalogueCert.T204.orbit_rank_rat
  · exact Rank.CatalogueCert.accurate_262.orbit_rank_rat
  · exact Rank.CatalogueCert.accurate.orbit_rank_rat
  · exact Rank.CatalogueCert.canonical.orbit_rank_rat
  · exact Rank.CatalogueCert.rational.orbit_rank_rat
  · exact Rank.CatalogueCert.sparse.orbit_rank_rat
  · exact Rank.CatalogueCert.T204.orbit_rank_rat
  · exact Rank.CatalogueCert.T204.orbit_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate.orbit_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_16ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.orbit_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.orbit_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.canonical_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.canonical.orbit_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.rational_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.rational.orbit_rank_rat
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.sparse_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.sparse.orbit_rank_rat
  · exact Rank.CatalogueCert.Moran_Schwartz_Yuan.orbit_rank_rat
  · have h := Rank.LwhOne.orbit_rank_rat
    rw [Rank.LwhOne.raw_table_binding] at h
    rw [orbitDifferential_range]
    exact h
  · have h := Rank.AgarwalTwo.orbit_rank_rat
    rw [Rank.AgarwalTwo.raw_table_binding] at h
    rw [orbitDifferential_range]
    exact h
  · have h := Rank.AgarwalReplacement.orbit_rank_rat
    rw [Rank.AgarwalReplacement.raw_table_binding] at h
    rw [orbitDifferential_range]
    exact h

theorem all_orbit_rank_mod3 (p : Presentation) :
    Module.finrank (ZMod 3) (LinearMap.range
      (orbitDifferential (actualPresentation (ZMod 3) p))) = 141 := by
  cases p
  · exact Rank.CatalogueCert.T201_balanced.orbit_rank_mod3
  · exact Rank.CatalogueCert.T201.orbit_rank_mod3
  · exact Rank.CatalogueCert.T202.orbit_rank_mod3
  · exact Rank.CatalogueCert.T204.orbit_rank_mod3
  · exact Rank.CatalogueCert.accurate_262.orbit_rank_mod3
  · exact Rank.CatalogueCert.accurate.orbit_rank_mod3
  · exact Rank.CatalogueCert.canonical.orbit_rank_mod3
  · exact Rank.CatalogueCert.rational.orbit_rank_mod3
  · exact Rank.CatalogueCert.sparse.orbit_rank_mod3
  · exact Rank.CatalogueCert.T204.orbit_rank_mod3
  · exact Rank.CatalogueCert.T204.orbit_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate.orbit_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_16ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.orbit_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.accurate_262_47ALT_composed.cronosTable_parent] using Rank.CatalogueCert.accurate_262.orbit_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.canonical_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.canonical.orbit_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.rational_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.rational.orbit_rank_mod3
  · simpa only [actualPresentation, presentationRaw, presentationScale,
      Brent.Paper2.Early.Catalogue18.sparse_ALT_composed.cronosTable_parent] using Rank.CatalogueCert.sparse.orbit_rank_mod3
  · exact Rank.CatalogueCert.Moran_Schwartz_Yuan.orbit_rank_mod3
  · have h := Rank.LwhOne.orbit_rank_mod3
    rw [Rank.LwhOne.raw_table_binding] at h
    rw [orbitDifferential_range]
    exact h
  · have h := Rank.AgarwalTwo.orbit_rank_mod3
    rw [Rank.AgarwalTwo.raw_table_binding] at h
    rw [orbitDifferential_range]
    exact h
  · have h := Rank.AgarwalReplacement.orbit_rank_mod3
    rw [Rank.AgarwalReplacement.raw_table_binding] at h
    rw [orbitDifferential_range]
    exact h

/-- The exact kernel dimension for every rational presentation, not just the
DPS48 representative. -/
theorem all_orbit_kernel_dimension_rat (p : Presentation) :
    Module.finrank Rat (LinearMap.ker
      (orbitDifferential (actualPresentation Rat p))) = 3 := by
  have h := (orbitDifferential (actualPresentation Rat p)).finrank_range_add_finrank_ker
  rw [all_orbit_rank_rat p, Module.finrank_fintype_fun_eq_card] at h
  change 141 + _ = 144 at h
  omega

theorem all_orbit_kernel_dimension_mod3 (p : Presentation) :
    Module.finrank (ZMod 3) (LinearMap.ker
      (orbitDifferential (actualPresentation (ZMod 3) p))) = 3 := by
  have h := (orbitDifferential (actualPresentation (ZMod 3) p)).finrank_range_add_finrank_ker
  rw [all_orbit_rank_mod3 p, Module.finrank_fintype_fun_eq_card] at h
  change 141 + _ = 144 at h
  omega

/-- There are no additional rational infinitesimal stabilizer directions:
the universal three scalar gauges exhaust the differential kernel. -/
theorem all_orbit_kernel_span_rat (p : Presentation) :
    LinearMap.ker (orbitDifferential (actualPresentation Rat p)) =
      Submodule.span Rat (Set.range (gaugeVec (K:=Rat))) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨h,rfl⟩
    exact gaugeVec_mem_ker _ h
  · rw [finrank_span_eq_card gaugeVec_independent,Fintype.card_fin,
      all_orbit_kernel_dimension_rat]

end Brent.Paper2.SymmetryClassification
