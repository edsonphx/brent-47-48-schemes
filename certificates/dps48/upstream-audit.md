# Independent regeneration of original coefficient data

The additional upstream verification closes the regeneration limitation in the
twenty-stage arithmetic replay. In fresh extractions of the pinned original
coefficient archive and its nested sources, the graph weights, square factor,
raw donor pencil, normalization and 32 adjugate coefficients were regenerated.
All 128 resolvent-product quotient identities were checked exactly. All 64
reduced resolvent numerators and cancellation records, the nine trace
contributions, and the final trace selector (6588 numerator terms, 264
denominator terms) matched the archived values byte for byte. The perturbed
adjugate numerator was rejected. The 32 independent diagonal linearized
cross identities vanished over the full rational function field; parity
gives the other 32. The downstream compact certificates were bound to the
original coefficient data by 135 explicit comparisons, and the original
archive manifest and 12 nested-source bindings passed.

The original arithmetic replay returned exit code 0 for all twenty stages.
The additional upstream stages were executed independently in clean
extractions, with all checks passing. The new publication wrapper's receipt
verification mode returned exit code 0. The new convenience wrapper has
not been rerun as a single fresh arithmetic invocation. This is a
computer-assisted proof, not proof-assistant formalization or external peer
review.

## Archive hashes

The standalone offline publication bundle contains the twelve compact
certificate ZIPs, the original coefficient archive, both execution receipts,
logs and replay scripts:

    6a544701f406d9423d98542ff61e46b757fda843c6db0580d47c63d1c55cc2f7  DPS48_final_publication_bundle.zip

A smaller supplement contains the additional executed logs, replay scripts
and 114-entry upstream manifest:

    c1daf8cbef162713bff956d4b7e73e2e6dafc4549ff928fa0657ec3d7cbede63  DPS48_upstream_regeneration_receipt.zip

The original coefficient archive is pinned at

    997af26e1dcb009b7d0c6d579b729057b4910285756127b640456f4e5586096d  agent_5_cycle_195_four_slot_correction.zip

The upstream receipt SHA-256 is
ec81a7bc6bb97cb44f5d7583d9f6f94a4477f319d3d55792995245230b98f9a5.
The publication receipt SHA-256 is
d6d5cec6ee79881a919c55eff41082d84880bdd13e74eb8f396ddd913974ba7a.
Neither of these binary ZIPs is embedded in the Git checkout.

From the standalone publication bundle, run

    bash verify_publication.sh --check

to validate the delivered receipts and all input hashes, or

    bash verify_publication.sh /path/to/new-output 4

for a fresh replay of the arithmetic chain and original-source regeneration.
The latter uses the existing checkpointed arithmetic runner followed by the
upstream verifier. No historical intermediate output is trusted merely
because its hash matches: the identities above are checked by regeneration
or exact polynomial arithmetic.

The theorem statement and scope of the marked characteristic-zero DPS48
result in the current manuscript are unchanged. The additional evidence
supports the same full-field nonlinear compatibility proof, including its
linearized cross coefficient constraints, rather than a new assumption on
the marked or relative local ring.
