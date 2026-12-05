# SYMMETRY_CLASSIFICATION — binary representative provenance closure candidate

## Independently verified evidence

All six stored binary presentations have now been compared coefficient-by-coefficient with external original or author-published data. AT47 (DeepMind's exact pinned NPZ), KM47 (Moosbauer's exact original expression file) and Gamma47-B (Zaru's pinned JSON) have byte-level SHA-256 pins independently recomputed from original GitHub content. Tomar's five published representative tables were independently transcribed from Hexagon 2611.00375v2, Appendix A, Table 6, LaTeX lines 587–633, and exactly compared against the ordered Lean tables. All six require a single third-factor transpose from the source's cyclic convention. The stored Lean tables were unchanged.

Five-table numeric transcription SHA-256: `c8755690828104be6864272f77c4ae8cbcb2bd8c6c3c984f21f6c39482b1667e` (not a hash of the whole LaTeX file). The published AT47 and KM47 masks also coincide with the independently retrieved primary data. Six distinct tables: 13,536 coefficients and 24,576 Brent equations independently replayed, zero mismatches. The five Tomar tables alone account for 11,280 coefficients and 20,480 equations; do not double-count their overlap with the primary checks.

Gamma negative control: without the third-factor transpose, 180 ordered coefficients and 96 tensor equations disagree. The current input manifest omits the explicit transposition flag for Gamma; this candidate does not modify the manifest or certified tables. Reconcile the metadata after verifying downstream use.

## New Lean declarations and audit

- AT47Source.table_binding, KM47Source.table_binding, Gamma47BSource.table_binding.
- TomarAppendix.AT47.original_masks_binding and TomarAppendix.KM47.original_masks_binding.
- TomarAppendix.{AT47,KM47,C3,C4,C5}.table_binding.
- SymmetryClassificationBinaryProvenanceAudit.lean: all ten axiom checks (three primary, two cross-source, five appendix).

All are uncompiled Lean candidates. The arithmetic receipts were produced independently in JavaScript; the provided standalone Python standard-library replay scripts have not been executed locally. No new kernel receipt is claimed. The published table is CC BY 4.0, attributed to Tejasvi Singh Tomar, https://hexagonmath.org/2611.00375v2. The source replay script can be run against a local copy of main.tex or the exact public source URL.

## Distinct gates

1. Published representative/table correspondence: arithmetic replay complete for all six.
2. Pinned Tomar code ZIP and exact member bytes: not authenticated; original download remained inaccessible. The published appendix provides independent literal evidence for C3/C4/C5 but is not that ZIP.
3. Original Kauers x47 and 47 census: not authenticated. Original directory snapshots, filenames, byte hashes, exact deduplication and explicit symmetry witnesses for all files remain required. Tomar's reported 99,101 + 19 file counts are external evidence only.
4. Kernel elaboration and axiom receipts: pending.

The candidate is detached to preserve the currently running shared CI; BOSS may integrate the additive paths and register the combined provenance audit cone in one batch. No existing certified table, release, workflow, input manifest or cache changed.
