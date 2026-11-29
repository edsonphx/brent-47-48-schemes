# Full-chain replay: DPS48 in characteristic zero

The completed audit uses the twelve compact certificate archives whose exact
SHA-256 digests appear in `ARCHIVES.sha256`. A fresh extraction is used for
each of the twenty independent stages. Successful checkpoints are retained
only with matching archive, script and log digests. Every stage was executed
and returned zero, and a final resumed invocation verified all twenty
checkpoints and returned **exit code 0**. A preceding interrupted attempt
was not counted as a success. The 662 distinct manifest records across the
twelve archives were independently checked as well.

`AUDIT_RECEIPT.sha256` is the original receipt of this completed run. Its
SHA-256 is `10582c37a047b016b40bdf732754d1853a6379be6cdeb2c1e251414e767d87fa`.
The complete, unedited stage logs, exit files, checkpoint records, script,
status and receipt are in `audit-receipts.zip`. Extract it into a clean
directory and run `sha256sum -c AUDIT_RECEIPT.sha256` from that directory.
The receipt archive SHA-256 is
`fc22d2c8c5e82fdd569ea8f461eecbe2eff6be805e88decbcac79ca2c8d2998d`.
The ZIPs of the mathematical inputs are supplied separately in the full
certificate bundle; they are not embedded in this Git checkout. To replay
all twenty stages, put those original ZIPs in an input directory and run

    bash certificates/dps48/verify_full_chain.sh /path/to/archives /path/to/new-audit 3

Use a new output directory for a completely fresh execution. The script
requires Python 3.11+, NumPy, SymPy, C++17, GMP, OpenMP, Bash and sha256sum.
The optional `AUDIT_STAGE_TIMEOUT` is a per-stage timeout; an interrupted
stage is never recorded as successful. On incomplete runs the receipt is
named `INCOMPLETE_RECEIPT.sha256` and the exit status is nonzero.

`verify_historical_bindings.py` and `historical_bindings.log` additionally
compare the actual correction and coefficient files with the three original
historical archives. These checks do not replace polynomial identity tests.
The original archives are identified by hashes in the script and are
optional inputs to this additional provenance check.

The theorem in the revised manuscript uses the complete algebraic
compatibility, boundary, relative ideal-membership, ordered recovery and
ambient reduction argument. The direct image-transfer proof uses a regular
ten-dimensional relative local ring; the component through the actual
rational anchor is unique, and the closure of its image is irreducible.
The compatible image has dimension eight and contains the marked point;
all its receiver five-minors vanish, whereas a five-minor is nonzero on the
relative image closure. The inclusion is strict, and the normalized core
has local dimension nine. The established formal ambient equivalence adds
142 free variables. The resulting characteristic-zero dimension is 151.
The proof is computer-assisted and not a proof-assistant formalization or
an assertion of independent external peer review. Earlier notes describing
conditional intermediate steps are retained as historical records; their
remaining obligations are resolved by the full chain described in the
revised proof.


## Independent upstream regeneration

The additional raw-source replay is documented in [upstream-audit.md](upstream-audit.md). All 32 cofactor coefficients, 128 resolvent quotient products, 64 reduced resolvents, nine trace parts and 32 independent linearized cross entries passed. The original trace selector was regenerated exactly, and 135 downstream input comparisons passed. The publication bundle includes the additional receipt and replay scripts.
