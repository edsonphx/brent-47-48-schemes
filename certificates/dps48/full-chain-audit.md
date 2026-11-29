# Consolidated exact replay at 03c8bda

The checkpointed audit ran all twenty specified stages from fresh per-stage
extractions of the twelve pinned archives. The final invocation verified the
completed checkpoints and returned exit code 0. AUDIT_RECEIPT.sha256 records
63 hashes covering the runner, archive manifest, status and every stage log,
exit code and checkpoint. The receipt has SHA-256
10582c37a047b016b40bdf732754d1853a6379be6cdeb2c1e251414e767d87fa.

The complete offline data bundle is DPS48_full_chain_bundle.zip
(SHA-256 ece336e618861a6faaf3bb32ef744a21b7bcc7b28a8df1636d3265ca0b24c429).
The separately packaged DPS48_full_audit_receipt.zip contains the executed
logs and manifest (SHA-256
786631b707ebb47cd2bc9375bba22e8b04a7bb627bb3dc9972116fbd46ec7c90).
These two binary archives are not stored in this Git checkout.

To reproduce with the twelve archives in a directory called archives, run

    bash certificates/dps48/verify_full_chain.sh archives audit-output 3
    (cd audit-output && sha256sum -c AUDIT_RECEIPT.sha256)

Use a fresh output directory for an entirely fresh replay. Reusing the
directory resumes only checkpoints bound to the input archive, command,
runner and log hashes. Python 3.11+, NumPy, SymPy, Bash, C++17 and GMP are
required; keep assertions enabled.

The proof-level irreducibility argument does not require a rational
parameterization. A regular local ring of dimension ten at the relative
anchor is a domain. There is precisely one irreducible component through
that point; one can shrink to an irreducible open neighborhood U of the
point in that component on which the aggregate map is a morphism.
Its image closure C is irreducible. The rank-four divisor maps dominantly
onto the absolute compatible image closure B. If the full residual
equations vanish in that same regular local ring, C lies in the
compatible aggregate scheme. A nonzero Schur normal witnesses a
receiver five-minor that vanishes on B but not C, hence the strict
inclusion B in C implies dim C >= 9.

This receipt establishes computational completion of the specified
twenty-stage replay. It is not a formal proof-checker for every written
lemma and does not regenerate every historical intermediate cache.
In particular, the provenance supplement's optional upstream cofactor
reconstruction and original resolvent/trace-cache generation are not
executed in this driver. The proof-level use of those archived identities
must be distinguished from an end-to-end reconstruction from raw tensor
data. No new conjectural geometric hypothesis is introduced by the
irreducibility argument.

## Final manuscript status

See [AUDIT.md](AUDIT.md) and [final-proof.tex](final-proof.tex) for the final proof and completed replay. The older conditional criterion is superseded. The actual logs are now tracked in [audit-receipts.zip](audit-receipts.zip).


## Independent upstream regeneration

The additional raw-source replay is documented in [upstream-audit.md](upstream-audit.md). All 32 cofactor coefficients, 128 resolvent quotient products, 64 reduced resolvents, nine trace parts and 32 independent linearized cross entries passed. The original trace selector was regenerated exactly, and 135 downstream input comparisons passed. The publication bundle includes the additional receipt and replay scripts.
