import Brent.Paper2.SourceProvenance.Kauers.X47Snapshot

/-! Source audit only; a successful kernel run is still required. -/
#print axioms Brent.Paper2.CatalogueExtension.reordered_equivalent
#print axioms Brent.Paper2.CatalogueExtension.file_equivalence
#print axioms Brent.Paper2.CatalogueExtension.file_solves
#print axioms Brent.Paper2.CatalogueExtension.file_integral_geometry
#print axioms Brent.Paper2.CatalogueExtension.file_integral_local_iso
#print axioms Brent.Paper2.CatalogueExtension.file_binary_local_iso
#print axioms Brent.Paper2.CatalogueExtension.file_binary_geometry
#print axioms Brent.Paper2.CatalogueExtension.file_no_lift
#print axioms Brent.Paper2.CatalogueExtension.x47_extension
#print axioms Brent.Paper2.CatalogueExtension.recoveredDirectoryCoverage

-- Standalone audit: do not import an unregistered top-level audit library.
#print axioms Brent.Paper2.SourceProvenance.Kauers.directory47_equivalence
#print axioms Brent.Paper2.SourceProvenance.Kauers.directory47_filename_injective
#print axioms Brent.Paper2.SourceProvenance.Kauers.directory47_counts
#print axioms Brent.Paper2.SourceProvenance.Kauers.directory47_integral_geometry
#print axioms Brent.Paper2.SourceProvenance.Kauers.directory47_binary_geometry
#print axioms Brent.Paper2.SourceProvenance.Kauers.directory47_no_lift

#print axioms Brent.Paper2.CatalogueExtension.x47_canonical_equivalence
#print axioms Brent.Paper2.CatalogueExtension.x47_canonical_classes
#print axioms Brent.Paper2.CatalogueExtension.x47NormalizedCoverage
#print axioms Brent.Paper2.CatalogueExtension.x47OrderedCoverage
#print axioms Brent.Paper2.CatalogueExtension.x47_normalized_extension
#print axioms Brent.Paper2.CatalogueExtension.x47_ordered_extension
#print axioms Brent.Paper2.CatalogueExtension.original47Coverage

#print axioms Brent.Paper2.CatalogueExtension.directory47Table_eq_point
#print axioms Brent.Paper2.CatalogueExtension.point_cyclic_mask
#print axioms Brent.Paper2.CatalogueExtension.original47_source_mask
#print axioms Brent.Paper2.CatalogueExtension.original47_source_literal
#print axioms Brent.Paper2.CatalogueExtension.original47SourceCoverage
#print axioms Brent.Paper2.CatalogueExtension.original47_source_integral_geometry
#print axioms Brent.Paper2.CatalogueExtension.original47_source_no_lift
#print axioms Brent.Paper2.CatalogueExtension.x47_ordered_no_lift
#print axioms Brent.Paper2.CatalogueExtension.x47_normalized_no_lift

#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotCoverage
#print axioms Brent.Paper2.CatalogueExtension.x47_snapshot_extension
#print axioms Brent.Paper2.CatalogueExtension.x47_snapshot_no_lift
#print axioms Brent.Paper2.CatalogueExtension.x47_snapshot_integral_geometry

-- Strict source access: successful decoding excludes defaulted digits.
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotDigit?_sound
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotRecordValid_sound
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotPermutation?_sound
#print axioms Brent.Paper2.CatalogueExtension.x47_snapshot_checked_extension

-- Source-facing coverage rejects missing, malformed and backward swaps.
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotRecordValid_swap
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotRecordValid_order
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotTable?_sound
#print axioms Brent.Paper2.CatalogueExtension.x47SnapshotTable?_none_iff
#print axioms Brent.Paper2.CatalogueExtension.x47_snapshot_checked_table_extension
#print axioms Brent.Paper2.CatalogueExtension.x47_snapshot_checked_table_no_lift
