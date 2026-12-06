# Upstream coefficient regeneration checkpoint

This checkpoint concerns items 43 and 53 of the publication audit. It does
not establish item 3 (exhaustive original catalogue provenance). It does
not constitute Lean kernel acceptance. The independent computations use
exact integer arithmetic and do not execute the archived verifier.

## Executed scope

| Stage | Result |
| --- | --- |
| Original physical source gauge entries | 64/64 |
| Adjugate quotients from signed 3x3 minors | 32/32; 178084 monomials |
| First matrix-product quotients | 32/32 |
| Second matrix-product quotients Z | 128/128; 4240154 monomials |
| Inverse and primitive weight numerators | 4/4; 3039 monomials |
| Bulk resolvent W numerators | 64/64; 2465070 monomials |
| Trace contributions | 9/9; 1332350 monomials |
| Trace numerator and denominator | 6588 and 264 monomials; four-slot support verified |

The original denominators and normalization are retained. Reconstructed
numerators are compared with the archived coefficient dictionaries, with
exact polynomial residual checks. The use of a previously archived
intermediate in a downstream run is covered by its separate independent
regeneration. This is a chain of executed coefficient checks, not a
single independent kernel proof.

## Reproducible inputs and script identity

Definitive archive SHA-256:
`ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992`.

Nested upstream archive SHA-256:
`997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d`.

Historical execution script hashes remain in their individual JSON
receipts. A subsequent exact Git-blob comparison at revision
`1f0559fe7e765935d1969df3d0413d26ae98c2a5` established:

| Script in verification/ | Git blob at checkpoint | SHA-256 of checked-in bytes | Relationship to execution |
| --- | --- | --- | --- |
| verify_inverse_weights.py | fcdf3402e5942df755166fecc3c4dc9f03966902 | d6d70b6468df7562b032b282d4b3d5afdd96420f293319451ef040dde031846d | Optimized decode, unique archive members and strict zip lengths; exact checked-in bytes rerun with all four numerators passing |
| verify_source_adjugates.py | 1e0914c529305007a08ac594a845f0b5e3c3a924 | f4973c5b4c25945afb24523b2567d2f9c554ebe568852ea73f1e60c8f631f957 | Exactly two blank lines removed from the executed script; every nonblank line unchanged |
| verify_resolvent_numerators.py | b3f6d2220ae0d9aca3d667e01d00bae4ca445f9e | 6833d1bf06286ed87a1162216fa8435e36d44e457e51bcbb275f750531a73ff0 | Byte-identical executed main script |
| verify_trace_selector.py | 4b2c421b943e1b481f6ea1c908bd7a36ed419055 | 0303a4453d4cac7434aefe775ef1e632d602852209bdc40023afd36c6c2e4547 | Byte-identical executed main script |

The historical downstream executions used the earlier inverse-weight
helper SHA-256
`6df13a30539f7ebd0338b80e7f2074f0bfc8f54cfefe8c7cdb8b87f188f6361f`.
They were not all rerun using the optimized helper. The historical
adjugate script SHA-256 was
`6b4e5c2d914ff62998308244c4530877058862ad7d62ccf36f7b6ab8a0c49fa0`.
The difference is whitespace only.

Individual regeneration receipts:
- inverse_weight_regeneration_receipt.json
- source_adjugate_regeneration_receipt.json
- resolvent_numerator_regeneration_receipt.json
- trace_selector_regeneration_receipt.json

## Formal source and remaining limitations

The new standalone entrypoint `lean/UpstreamCoefficientAudit.lean`
selects 17 existing formal identities covering the weighted source,
resolvent, trace normalization and actual donor division. No Lean
invocation was made. The entrypoint does not depend on a Python oracle.

The selected correction reconstruction is still incomplete. The first
selected row, column 1, passed exact reconstruction of the graph weights
and 715402 forcing monomials (12 donor slots, five archived coefficient
files). Graph weights for column 2 passed, but the subsequent forcing
reconstruction reached the local time limit. This partial execution is
not a completed correction receipt. The remaining selected forcing and
eta reconstruction must pass before item 53 can be closed.

The original exhaustive x47 catalogue remains unavailable, as do the
original 47 HTTP response bytes. Do not upgrade item 3 on the basis of
the reconstructed historical tables. Item 43 has advanced through the
upstream coefficient chain, but exhaustive literal publisher
correspondence is not asserted by this checkpoint.

No Lean build, CI dispatch, new branch, or paid Cloud job was performed.


## Successor checkpoint — selected correction, eta and ambient source

Reviewed revision: `4eb6f74ca9a508bd0f6521bcc9804676fb7643cf`.

The preceding selected-correction limitation is superseded by executed
exact arithmetic. Both rows and both columns now pass. The original graph
and source coefficients determine the forcing and the triangular equations;
no archived executable, interpolation or specialization is used.

| Stage | Executed result |
| --- | --- |
| Selected graph coefficient checks | 44 |
| Complete forcing polynomials | 4, with 2,380,296 regenerated monomials |
| Archived selected coefficient files | 28 exact comparisons |
| Selected Y rational numerators | 16/16, 18,204 monomials |
| Full triangular polynomial identities | 4/4 |
| Graph mixing fractions | 4/4 |
| Eta rational numerators at original denominator normalization | 16/16, 22,316 monomials |
| Trace-free donor slots | 4/4 |
| Exact byte comparisons to three downstream archive copies | 12/12 |

The regenerated eta numerator/denominator pairs coincide with the exact
files consumed by the donor-division and four-slot provenance archives.
In particular the four eta-original files, already compared with the
Lean source in source-coefficient-correspondence.md, are byte-identical
to the corresponding upstream outputs. All 16 denominators are nonzero
and their archived normalization is retained.

The previously missing original line-incidence chart was recovered from
the authenticated nested ambient source ZIP. Fresh rational reconstruction
solves 45 triangular substitutions, verifies 192 line coordinates,
48 original shared groups, all 96 generic incidences and 192 exterior
line IDs. A separate exact comparison of the three original generic core
subspace matrices matches all 384 embedding entries, 24 pivots, all 32
exterior weights, and the 96 exterior normalization factors. All 2,304
original sparse marked factor coordinates are reconstructed. The generic
core-subspace and weight choices themselves are read from the authenticated
external certificate, not independently derived.

The small Lean module `Archive/Ambient/RecoveredInventory.lean` binds
the recovered original incidence, exterior/core labels, line IDs and
pivots to the existing Lean certificates without an assumed premise.
`lean/AmbientArchiveProvenanceAudit.lean` provides eight focused axiom
entrypoints. No existing heavy production certificate was changed.

Reproducers, exact executed Git blobs and receipts (paths in verification/):

| Script | Executed Git blob | Receipt |
| --- | --- | --- |
| verify_four_slot_correction.py | b2850527f2277f6b7612e14b070a3cf1dd74c431 | selected_correction_regeneration_receipt.json |
| verify_eta_coefficients.py | 6b37a0c3c034605a4e74b6186e453ff7c5038d48 | eta_regeneration_receipt.json |
| verify_eta_archive_chain.py | 0422fad923547da4999d8f4c3e005ee3eac27f57 | eta_archive_chain_receipt.json |
| verify_incidence_archive.py | 85e75a55d3c5c68947dfc78dbf1fa72d491b9319 | incidence_regeneration_receipt.json |
| verify_ambient_source.py | 56034ead5e28f0db5d3a95958d1210825f55e12a | ambient_source_binding_receipt.json |

For the selected correction, invoke the script separately with row 0 and
row 1. For eta and the archive-chain comparison use only the bundle path.
The incidence and ambient checkers accept the bundle path and a checkout
containing the pinned Lean blobs. All five committed scripts were compared
against the executed Git blob hashes. Arithmetic mismatches: zero.

Scope decision: the specific selected forcing/Y/eta gap in item 53 is
now discharged as independent exact reconstruction from the authenticated
and previously regenerated source inputs. This is not a claim that every
historical coefficient table and witness choice in the manuscript was
independently derived. Item 43 gains the original incidence, embedding,
weight and eta provenance. Exhaustive higher-order jet archive comparison
and the remaining full publication-wide source inventory still require
verification. Item 3 remains blocked on the original exhaustive Kauers
snapshot. All final kernel and trust gates remain pending; no Lean,
CI, paid Cloud job or archived verifier was run.

## Supplementary source archive

The publication-added auxiliary reproduction programs are now preserved as
non-executable text in [publication-reproduction](publication-reproduction/README.md).
Original script paths and executed blob identities in this document remain
historical references to the pinned revisions; see the
[archive manifest](publication-reproduction/manifest.json) for exact byte-level
mapping and restoration in a separate worktree. The mathematical Lean sources,
historical receipt JSON files and build infrastructure are unchanged by this
archival step.

## Final source audit integration

The independent sixth-order jet reconstruction is now explicitly imported by `lean/FiniteJetCertificateAudit.lean` and registered as a target in its existing closure group. For exact current manuscript scope and the outstanding execution boundary, see [manuscript-certificate-evidence-inventory.md](manuscript-certificate-evidence-inventory.md). The previous statements about missing Kauers source are superseded by [kauers-catalogue-coverage.md](kauers-catalogue-coverage.md); earlier limitations remain historical at their stated checkpoints. No kernel or external replay is claimed by this update.
