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
