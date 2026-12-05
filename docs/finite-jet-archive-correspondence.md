# Independent finite-jet archive correspondence

> **Archived reproducer.** The scripts named below were moved out of the active tree and kept as inert text: `verification/verify_jet_archive_binding.py` → [`docs/publication-reproduction/source/verification/verify_jet_archive_binding.py.txt`](publication-reproduction/source/verification/verify_jet_archive_binding.py.txt), `verification/verify_jet_seed_binding.mjs` → [`docs/publication-reproduction/source/verification/verify_jet_seed_binding.mjs.txt`](publication-reproduction/source/verification/verify_jet_seed_binding.mjs.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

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


## Executed full comparison and independent reconstruction

Successor receipt:
`verification/finite_jet_degree_six_regeneration_receipt.json`
(commit `1c8e77f2dc80c6ef9bd8a3f12978d04be3934fea`).

The preceding limitation is superseded. The actual 36,276,619-byte
original higher-order NPZ was fetched and independently hashed:
Git blob `c34765cbf8e266d30bd6c290db640836831e4dec`,
SHA-256 `650427e55d653b3d1cd0f8998484628ea61c8147d66a3f554ae0f7259fdad6ba`.
ZIP CRCs and NPY shapes/dtypes were checked, and all 64 degree 3–6
blocks were decoded from the actual pinned Lean blobs using a separate
hex-digit reader. The canonical ordered signed int32 little-endian
coefficient digest agrees with the original for each block. Together
with the executed seed comparison, this covers all 65 archive blocks
and 18,450,432 coordinates in degrees 0–6.

Independent reconstruction used the authenticated original point and
ten normalized tangent seeds, not any stored higher-order coefficient.
Dense mod-3 elimination independently selected the original tangent
rows; a fixed 2,153-column Jacobian minor and zero free-coordinate
normalization give each higher coefficient equation. A modular solve
at 998244353 gives a centered candidate, followed by all 4,096 exact
integer residual equations. Shared lower-degree pair convolutions
have checked absolute sum bounds strictly below 2^52, making their
integer binary64 operations exact. All 7,997 nonlinear rows
(18,425,088 coefficients, 32,755,712 nonlinear tensor equations)
were reconstructed; the quadratic array was compared directly, and
the cubic through sextic arrays matched the original per-block
digests. The same digests match the current Lean literals. The
maximum reconstructed absolute coefficient was 59,573,888.

Reproduce on a little-endian x86-64 host with Python/NumPy and
GCC/OpenMP, from the repository root:

    cd verification
    python prepare_finite_jet_seed.py
    g++ -std=c++17 -O3 -march=native -fopenmp regenerate_finite_jets.cpp -o /tmp/regenerate_finite_jets
    OMP_NUM_THREADS=4 /tmp/regenerate_finite_jets seed.bin /tmp/finite-jet-degree 6

Compare each output's signed int32 row blocks against the original
archive manifest and regeneration receipt. The exact executed source
blobs are pinned in that receipt. The C++ arithmetic is independent
external evidence, not a trusted Lean proof oracle. No Lean build or
CI was triggered. The fixed point, tangent seed choice and free-coordinate
normalization are inputs to this reconstruction, not independently
discovered moduli parameters. This closes the finite-jet portions of
items 43 and 53; it does not by itself certify every other publication
source or the entire kernel acceptance gate.
