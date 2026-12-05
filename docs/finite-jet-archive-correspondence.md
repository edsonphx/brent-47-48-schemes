# Independent finite-jet archive correspondence

Items 43 and 46: the separate reader `verification/verify_jet_archive_binding.py`
compares the actual committed Lean constant, linear and higher-order literals to
the pinned original NPZ Git blobs. It does not import the data generator,
reconstruction script, or archived verifier.

The reader hashes the exact input bytes, independently selects the ten linear
rows by dense mod-3 elimination of the actual symmetry directions, validates
the ordered dispatch and all 65 block shapes, and decodes the stored signed
radix words by Euclidean quotient/remainder. Every coordinate is compared in
logical row order; the quadratic preimages are negated, and the higher-degree
arrays use their original stored order. A receipt is emitted only after all
checks pass and includes SHA-256 and Git blob hashes for the inputs.

Run from a checkout, independently of any Lean or CI job:

    python verification/verify_jet_archive_binding.py --self-test
    python verification/verify_jet_archive_binding.py --receipt jet-archive-binding.json

The script is an external provenance checker, not a mathematical proof oracle.
It does not prove the polynomial identities, regenerate the higher
coefficients from the equations, authenticate the other external nonlinear
archives, or establish global item 43/53 closure. The source-only addition
does not assert that the complete archive comparison has run.

The existing Lean accessor, storage layout and tensor identities are unchanged.

## Executed seed comparison

The independent connector-side replay retrieved the two original NPZ blobs and
14 Lean source files at revision `9c3b34faef23a20a515bafffd0e9da1ac144bb09`, checked their
Git blob SHA-1 and SHA-256 values, decompressed the ZIP members with CRC checks,
reproduced the mod-3 transverse selection, and decoded the quadratic literals.
All 152,064 coefficient coordinates in degrees 0, 1 and 2 matched exactly.
The original kernel and preimages are Fortran-order arrays; the comparison
used logical coordinates. The reproducible script is
`verification/verify_jet_seed_binding.mjs` and the executed evidence is
`verification/jet-seed-binding-receipt.json`. The script checks all source
file hashes against that receipt and refuses a different source snapshot.

The larger cubic through sextic archive was not compared in this run. The
full independent reader above remains to be executed on a checkout with
all archive bytes available. Neither receipt is a Lean kernel receipt or
independent reconstruction of the higher jets.
