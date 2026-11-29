# Verification scope — completed full-chain audit

The characteristic-zero local Krull and tangent dimensions at the original
ordered rational DPS48 point are both 151. The [final proof](final-proof.tex)
uses the compatible-family, relative spectral, ordered recovery and ambient
reduction chain.

The [audit report](AUDIT.md), [input hashes](ARCHIVES.sha256),
[receipt](AUDIT_RECEIPT.sha256) and [complete logs](audit-receipts.zip)
document all 20 successful stages and final exit code 0. All 662 records in
the twelve input-archive manifests passed. Historical coefficient bindings
were separately checked by `verify_historical_bindings.py`. All three
generic donor determinant tests were executed exactly.

The rank-eight image minor is 3794 modulo 3943 at the actual u=1 anchor;
the residual 84-square minor is 1785 modulo 3943 in the same physical
relative ring. Its regularity implies the irreducibility of the relative
image closure. The nonzero receiver five-minor gives the strict inclusion,
and the direct boundary contains the mark. The core dimension nine and
unrestricted ambient reduction give 151.

Earlier incremental notes retain their original historical scope. The
input ZIPs are separate from the Git checkout. The short checkout replay
and graph-only verifier remain independent checks of the earlier certificates.
No proof-assistant verification or external peer review is claimed.
The binary and mixed-characteristic results retain their original scope.


## Independent upstream regeneration

The additional raw-source replay is documented in [upstream-audit.md](upstream-audit.md). All 32 cofactor coefficients, 128 resolvent quotient products, 64 reduced resolvents, nine trace parts and 32 independent linearized cross entries passed. The original trace selector was regenerated exactly, and 135 downstream input comparisons passed. The publication bundle includes the additional receipt and replay scripts.

## Integral corollary

The [integral coordinate certificate](integral-local-coordinates.md) gives the nonzero original Jacobian minor modulo three. The characteristic-zero theorem then implies a formal power series completion over the 3-adic integers and a smooth 151-dimensional special fiber. The six-entry supplement manifest and the minor were checked in a fresh extraction. This additional deduction does not change the twenty-stage historical audit or replace its characteristic-zero proof.
