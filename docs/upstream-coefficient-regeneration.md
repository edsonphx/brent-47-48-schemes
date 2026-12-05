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
