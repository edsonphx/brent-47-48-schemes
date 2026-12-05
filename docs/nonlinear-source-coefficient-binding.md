# Original nonlinear source coefficient binding (items 43, 47, 53)

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/verify_nonlinear_source_coefficients.py` → [`docs/publication-reproduction/source/verification/verify_nonlinear_source_coefficients.py.txt`](publication-reproduction/source/verification/verify_nonlinear_source_coefficients.py.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

Reviewed mathematical source: 4b12f9be5fa833a22b85ff4182854a2c83fc7c96.
No Lean build, CI, or cloud job was requested.

Fresh independent offline arithmetic on recovered archives established:
- source160 polynomial denominator and all 256 entries match the physical
  formulas after the fixed row signs (4,5) and column signs (6,7).
  There are exactly 40 nonzero entry mismatches without this transport.
- graph162: all 16 rational column scale identities, the common source
  denominator, and all 256 entries each of H, E, M=H-E match exactly.
- All 16 physical Eraw fractions agree with odd-graph-factors and with
  graph162 after y=(w+z)(A+T)^2/(4AT), using exact rational arithmetic.
- The weighted-skew c_g fraction agrees with PhysicalSource.cg.
- The 16 expanded correction fractions (32 numerator/denominator lists)
  and 332-term adjugate denominator have identical canonical coefficient
  fingerprints on the archived and Lean-encoded sides. Simultaneous
  numerator/denominator sign is the only normalization.
- Archive hashes are pinned in the existing archive authentication receipt.

The new ArchiveCoordinateGauge Lean module makes the polynomial and
rational sign transport explicit: sourceDen(flip b)=-sourceDen(b),
so the lower-block rational gauge is not the same as the polynomial
gauge. This is a source-level proof candidate, not a kernel receipt.

The new verification/verify_nonlinear_source_coefficients.py is a
standalone direct-dictionary reproducer, not an archived driver. It
reads the actual pinned Lean sources, authenticates the two original
archives and fails on a coefficient mismatch or changed source blob.
The arithmetic components above were executed separately; this exact
combined convenience script has not yet been run from a full checkout
in this environment (network access to raw GitHub was unavailable).

Scope boundaries: this does not claim to regenerate every historical
upstream certificate, establish the exhaustive Kauers x47 census, or
bind all coefficient tables outside these specific nonlinear sources.
It checks the weighted-skew scalar, not every intermediate weighted
skew construction. Items 3,43,53 remain open in their exhaustive scope.
Item 47 gains direct provenance for the original four-slot correction
and physical source/graph data, but final acceptance requires the
complete dependency audit, remaining weighted-skew correspondence,
and exact-head kernel receipts. No public theorem weakened.
