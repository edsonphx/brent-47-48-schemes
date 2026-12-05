# Agarwal publisher source closure (items 43 and 53)

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/verify_agarwal_source.py` → [`docs/publication-reproduction/source/verification/verify_agarwal_source.py.txt`](publication-reproduction/source/verification/verify_agarwal_source.py.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

The original revised-evidence ZIP supplied by the owner exactly matches the published SHA-256 pin in scan-inputs.json. The complete 78-entry outer and 407-entry public dependency manifests were checked against the actual bytes. The nested review ZIP contains both strong12_obstruction/family_t2.json and alternative_raw16.json, with the recorded original SHA-256 hashes. Two other copies of family_t2.json were compared byte-for-byte.

The independent standard-library Python verifier reconstructs the twelve replacement factors from the source family, the published support partition, and the rational chart equations documented in the source evidence, without executing the archived programs or using the exported alternative coefficients in the reconstruction. It checks the 64 bottom, 512 chart, and 4,096 ambient coordinates, nonzero/distinct new tensor terms, and the full 4,096 Brent equations for each 48-term presentation. The regenerated replacement JSON is byte-identical to the source export. The full replacement order is the retained original terms followed by the twelve regenerated terms, not in-place replacement. The third factor is transposed and the factor denominators are respectively (1,8,16) and (4,8,32).

At the reviewed PR revision bea068ed3d75ac5da5940726f60b60d58369305f, the actual production rawRows and archived sourceRows were separately retrieved and compared exactly. The unpacked signed 32-bit coefficients were converted to little-endian signed int64 and hashed. Both 2,304-entry tables match the independently recovered publisher tables, and the literal family-degeneration tables 0 and 1 match as well. The existing all_manuscript_tables and table_binding Lean statements are unchanged. See the JSON receipt for exact hashes and source blob pins.

Reproduce the archive checks with:

    python3 verification/verify_agarwal_source.py /path/to/rigidity-jsc-revised-evidence.zip

This closes the identified Agarwal publisher authentication and exact replacement-regeneration subobligations. It does not assert that every historical certificate has been inventoried, that the Tomar original ZIP or Kauers census is authenticated, or that the Lean kernel has accepted the release. Item 3 is outside this change. The uploaded external ZIP is not added to the repository.
