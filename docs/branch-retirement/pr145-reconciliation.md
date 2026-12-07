# PR #145 semantic reconciliation

Source: `certificates/original-graph-center-candidates` at `2997629d5bec0d5892e8b1eac7a81f796aea8083`.
Reviewed central tip: `7021cf048d64955ccf24b5e29a2284e7b4a548ae`.
Merge base: `997e67797211ddc69ba8da476c4816a319fcbc2b`.

## Decision

Approve a history-only merge that retains the reviewed central Lean source and build/audit registrations. The single unique source commit changes eight Lean paths: three are byte-identical and five are completely represented by current implementations. All 73 original declaration statements are present, including the relocated coordinate and interpolation declarations, with no additional premises. All 17 original axiom audit queries remain. No source edits or duplicate audit files are needed.

This is source reconciliation evidence. No Lean, Lake, GitHub Actions, Cloud Batch, project generator, proof execution or axiom-audit execution was run. Kernel elaboration remains reserved for the separate release workflow.

## Per-path disposition

| Source path | Central file commit | Disposition |
|---|---|---|
| `lean/Brent/Paper2/Nonlinear/GraphCertificateClosure.lean` | `2cd7adfc53b7891febc6cd1031eaae63801da9db` | CENTRAL_SUPERSESSION_VERIFIED |
| `lean/Brent/Paper2/Nonlinear/GraphCertificateInterpolation.lean` | `ce22d5864393027e9f8a6398e809d80f34f353ae` | CENTRAL_SUPERSESSION_VERIFIED |
| `lean/Brent/Paper2/Nonlinear/GraphGaugeCenter.lean` | `1fc32fe71eb61673eed28ae36bf539bb043f68e8` | CENTRAL_SUPERSESSION_VERIFIED |
| `lean/Brent/Paper2/Nonlinear/GraphSecantCenter.lean` | `1fc32fe71eb61673eed28ae36bf539bb043f68e8` | EXACT_BLOB |
| `lean/Brent/Paper2/Nonlinear/GraphSecantDeterminant.lean` | `b90b6c9181a8ae77aca36b67006a4508e72131cf` | CENTRAL_SUPERSESSION_VERIFIED |
| `lean/GraphGaugeCenterAudit.lean` | `1fc32fe71eb61673eed28ae36bf539bb043f68e8` | CENTRAL_SUPERSESSION_VERIFIED |
| `lean/GraphSecantCenterAudit.lean` | `1fc32fe71eb61673eed28ae36bf539bb043f68e8` | EXACT_BLOB |
| `lean/GraphSecantDeterminantAudit.lean` | `b90b6c9181a8ae77aca36b67006a4508e72131cf` | EXACT_BLOB |

### GraphCertificateClosure.lean

The only branch-specific proof changes are actual_graph_left_zero and actual_graph_right_zero switching to coefficients_of_five_points and accepting n != 2. Both are retained centrally with identical normalized declarations. The central graph_sample_certificate additionally uses samples_at_of_residue_rank, original_anchor_sample_det_ne, original_anchor_final_chord_ne and unconditional samples_onCurve; gp_left_unit/gp_right_unit handle the center structurally using central_reference_det_ne_of_rank. All 27 source declaration statements are retained; none gains a premise.

Source blob: `50427c23e78cc34b4a6beab4bfb25732fb59f1a4`. Central blob: `5ec6829ff3fe1a11578346b2801f4a908d67361e`.

### GraphCertificateInterpolation.lean

All 19 source declarations retain their explicit statements. Six coordinate definitions/lemmas are provided by GraphPlaneCoordinates, and coordDet_ne plus the four new center/five-point results are provided by GraphFivePointInterpolation. That module is directly imported, preserving the original namespace/API. coefficients_of_five_points now proves invertibility of the actual five-sample matrix using the exact fourth-power coordinate determinant factor and recovers coefficients by injective mulVec, with exactly the original premises. The same-file six-point interface remains with elaboration repairs giving explicit coefficient goals. No duplicate definitions should be restored.

Source blob: `986bfa43c1fff5440b99f9e58ccac11ce68eaf72`. Central blob: `3578da033f2ea50d1cc48a1d2ea1779a87e7d244`.

| Original declaration | Current provider | Provider commit |
|---|---|---|
| `coord` | `lean/Brent/Paper2/Nonlinear/GraphPlaneCoordinates.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `coord_affine` | `lean/Brent/Paper2/Nonlinear/GraphPlaneCoordinates.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `cx` | `lean/Brent/Paper2/Nonlinear/GraphPlaneCoordinates.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `ct` | `lean/Brent/Paper2/Nonlinear/GraphPlaneCoordinates.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `coordDet` | `lean/Brent/Paper2/Nonlinear/GraphPlaneCoordinates.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `coord_line` | `lean/Brent/Paper2/Nonlinear/GraphPlaneCoordinates.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `coordDet_ne` | `lean/Brent/Paper2/Nonlinear/GraphFivePointInterpolation.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `initial_sample_center` | `lean/Brent/Paper2/Nonlinear/GraphFivePointInterpolation.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `center_coord_zero` | `lean/Brent/Paper2/Nonlinear/GraphFivePointInterpolation.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `central_evaluation_zero` | `lean/Brent/Paper2/Nonlinear/GraphFivePointInterpolation.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |
| `coefficients_of_five_points` | `lean/Brent/Paper2/Nonlinear/GraphFivePointInterpolation.lean` | `23dd6ffee6fda7360b54d11b0504522385297070` |

### GraphGaugeCenter.lean

All four original results survive with the original characteristic-zero wrapper interfaces. The central file also proves gauge_onCurve over every field, and generalizes the center, zero-frame and root-coordinate certificates to an explicit nonzero-two hypothesis. The original CharZero wrappers instantiate two_ne_zero. Keep these stronger generalizations and their wrapper interfaces.

Source blob: `751cbd222fbab8d295c3cc74a889456165604ae6`. Central blob: `e7ef94d47882fa46d9f7d16037ad98828ca6c624`.

### GraphSecantCenter.lean

Exact identical Git blob. The generalized four explicit-nonzero-two chord certificates and their characteristic-zero wrappers, as well as center definitions and internal polynomial identities, are preserved verbatim.

Source blob: `59aa025cba2757e1c80f9f88eead2e1c33f8da0f`. Central blob: `59aa025cba2757e1c80f9f88eead2e1c33f8da0f`.

### GraphSecantDeterminant.lean

All eleven source declarations retain their explicit statements and original ring/field assumptions, including unconditional sampleMatrix_det_chord_factors at zero denominators. Central proof repairs explicitly unfold finSumFinEquiv/Fin casts, witness the transposition indices as unequal, and identify the chord chain with the original ordered samples by h4-h7/hchain and a matrix extensionality proof. The source determinant formula, triangle factor, chord parameters, and sample ordering are unchanged.

Source blob: `ac1eeb07159264ef079a4674c8823f0ac5afee95`. Central blob: `ea3fdc5d72a21574ba9e1a7d70839e92d6878279`.

### GraphGaugeCenterAudit.lean

All four original axiom queries remain; four additional queries cover gauge_onCurve and the generalized nonzero-two certificates. Retain the expanded audit; there is no missing or duplicate query to restore.

Source blob: `f7b5d6f7e2703e37eb266a47f7f0cfa05f6bc59a`. Central blob: `c27c7b2d66be2f7889968b46c1aa6c93c5863140`.

### GraphSecantCenterAudit.lean

Exact identical Git blob; all eight source axiom queries and the original check are preserved.

Source blob: `8ca39b25eb897e7818ec996226e2a0a55f34d63a`. Central blob: `8ca39b25eb897e7818ec996226e2a0a55f34d63a`.

### GraphSecantDeterminantAudit.lean

Exact identical Git blob; all five source axiom queries are preserved.

Source blob: `b297449a481e5e69c3dab6602de2fcf41bcd5e5d`. Central blob: `b297449a481e5e69c3dab6602de2fcf41bcd5e5d`.

## Registration and trust

The original three audit files remain registered in lakefile.toml and in the integrated graph audit groups. The relocated five-point and plane-coordinate modules have their own audit registrations. The JSON companion records all supporting provider commits and blob IDs plus source-level import reachability. No trust gate is changed.

## Outstanding obligations

No missing mathematical contribution or new mathematical proof obligation was identified. Compilation, kernel checking and executing the existing axiom gates remain outside this source/history-only review. The source commit itself explicitly reported pending kernel verification; this review does not convert that historical status into a verification claim.

## Merge instruction

Preserve central source exactly; record this reconciliation in the merge/PR evidence; retain original source tip as an ancestor through a genuine merge. The only unique source commit is `2997629d5bec0d5892e8b1eac7a81f796aea8083`. Do not restore obsolete proof bodies or create duplicate relocated declarations/audits.
