# Additional publication source correspondence: obligations 43, 47 and 53

> Historical reproduction commands use the executable paths at the receipt-pinned revision. For archived publication-added programs, see [the separate worktree procedure](publication-reproduction/README.md) and [manifest](publication-reproduction/manifest.json). Do not restore scripts into the active Lean tree.

Reviewed source revision: 4b12f9be5fa833a22b85ff4182854a2c83fc7c96.
No Lean build, CI dispatch, archived-program execution or cloud job.
These are narrowly scoped provenance receipts, not a closure declaration
for all three obligations.

## External tangent and rational families

A fresh independent BigInt computation against the pinned GitHub source
revision compared the three external-tangent JSON files to the actual
Lean coefficients. All 4,608 affine coefficient slots, all 4,608
marked-coordinate values, and all 48 normalized rows agree.
The complete normalized Jacobian differential was reconstructed by
polynomial convolution from the affine JSON witness and actual LWH
numerators: 4,096 equations, six coefficient positions each (24,576),
zero nonzero coefficients. The 16 external terms agree.

A separate fresh BigInt computation parsed the original little-endian
int64 NPY table (55,424 bytes, 3 x 48 x 3 x 16), the four source chart
JSON files, and five actual Lean data files. The complete 11,520
ordered coefficient lists match. For each chart the 576 moving
coordinates are taken from its source JSON; the other 1,728 are
reconstructed from the original Laurent table at t=2 times the
unscaled chart denominator. The four source factor scales and
all five Lean denominator lists match. The chart numerator comparisons
include every zero and every complementary coordinate.

Reproducible checks (standard Node.js, fail closed on changed input blobs):
- `node verification/external_tangent_source_binding.mjs`
- `node verification/rational_family_source_binding.mjs`

The new Lean declaration
`Brent.Paper2.RestrictedTangents.External.SourceBinding.publication_external_coefficients`
is a candidate for exact literal correspondence of all three external
witness tables. It is included in the existing focused axiom audit.
Its kernel elaboration is deliberately not claimed.

## Original nonlinear correction and common adjugate denominator

The original publication ZIP was recovered from the owner's existing
archive collection, not from a substitute table. Its SHA-256 was
independently recomputed:
ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992.
The original four-slot correction ZIP also matches SHA-256
997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d.

Inside the definitive publication bundle the four original
eta-original/{0,1,2,3}.txt members were parsed independently in Python.
The actual base-64 Lean polynomials and slot formulas were expanded
in a separate BigInt computation. Canonical lexicographic signed
coefficient encodings (denominator leading sign normalized for each
rational entry) have identical SHA-256 values for all 16 numerator
and denominator pairs; 26,076 nonzero terms including repeated
denominators. The original adjugate input's final polynomial, in
(s,r,A,T,z,w), also matches the full decoded Lean denomData:
332 terms, identical canonical SHA-256
f586fa5df7fe9ab6c3d3c42ded289f75e6f3a98c26c323da8981f35b662d9cb4.

The added standalone Python checker performs direct equality of
the complete polynomial dictionaries, not merely hash equality:
`python verification/four_slot_correction_source_binding.py BUNDLE.zip`.
It checks bundle, nested archive, individual file hashes and both
Lean blob pins. It is independent of archived verifiers.

The fresh arithmetic described above ran in separate Python and
JavaScript computations. The committed convenience scripts have
not been invoked end-to-end in a common checkout in this session.
Do not record such an execution as having happened.

## Remaining scope

These results establish new evidence for literal rational-family,
external-witness and four-slot correction source correspondence.
They do not independently derive the witness, the parametrizations,
or eta from the original equations; that distinction remains material
to item 53. For item 47 the remaining literal source inventory includes
source160.json, graph162.json, weighted-skew189.json and any other
source-dependent coefficients not covered by the four-slot checker.
The full catalogue scope of item 3 is separate. The final exact-head
kernel, transitive axiom and manuscript audit gates remain pending.

## Executed independent affine external-tangent regeneration

The determined coefficients of the original affine external tangent
have now been reconstructed, rather than merely checked or copied.
The input is the original Laurent array (Git blob
`d8684b12334e95bba5ff2958c3bd6223e7ade258`) and the prescribed
32-term support (16 core and 16 external terms). The coefficientwise
Brent differential gives 24,576 equations in 3,072 unknowns, with
262,016 nonzero matrix entries. Deterministic row reduction over F3
selects 2,990 pivot columns and 82 free coordinates. The 82 free
coordinates are fixed to their original normalization values (12
nonzero seeds and 70 zeros); these are disclosed in the receipt.
Five exact linear lifting steps modulo 3, 9, 27, 81, and 243 recover
all pivot coefficients. Centering the lift gives the original integer
vector. All 24,576 integer equations are checked without overflow
(the maximum row L1 norm is 5,696 and the maximum coefficient is 80).
The target file is loaded only after reconstruction. The regenerated
file agrees byte-for-byte with the original 7,207-byte JSON, including
all 4,608 scalar coordinates and the zero complement.

Reproducer: `python verification/regenerate_external_tangent.py`.
The committed script was executed with byte-identical pinned input
blobs in a local scratch directory (21.482 seconds in that run).
See `verification/external-tangent-regeneration-receipt.json` for exact
script, source, target and pivot-order digests and the normalization.

This closes the determined-coordinate regeneration gap for this one
external tangent, not an independent derivation of its chosen support
or gauge seeds, nor exhaustive item 53 across all historical tables.
The mathematical tangent claim still uses its existing Lean-native
certificate, and kernel acceptance remains pending.
