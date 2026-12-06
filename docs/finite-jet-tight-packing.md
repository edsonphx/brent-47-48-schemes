# Finite jet certificate — tighter signed-radix replay

The independent archive replay previously packed 4096 tensor coordinates
with radix 2^160. The new checker uses radix 2^60, checking the following
degree-specific absolute bounds on the actual evaluated factor rows:

| Degree | Bound |
| ---: | ---: |
| 0 | 8 |
| 1 | 1536 |
| 2 | 19008 |
| 3 | 1885248 |
| 4 | 137759616 |
| 5 | 25586648064 |
| 6 | 2779479318528 |

For each degree d the exact envelope is 48 times the sum of the products
of those bounds over all ordered triples of degrees summing to d.
The degree 6 envelope is 189276969100640256 (< 2^58). Lean checks every
degree envelope against 2^60 and the actual row values against the bounds.
The existing exact signed-digit zero theorem then establishes all 4096
coordinates, and the original 160-bit packed-zero interface is derived
symbolically without computing that integer.

The packed coordinate stride drops from 160 to 60 bits (62.5% reduction);
the nominal cube width drops from 655360 to 245760 bits. This is a reduction
in integer operand width, not a measured time or peak RSS improvement.
All original source data, node count, degrees, tensor entries, publication
statements and axiom constraints are unchanged. Only the new audit-branch
JET_CERTIFICATE replay layer is modified; release/base modules and caches are untouched.
A build, actual time/RSS measurement and frozen-head kernel receipt remain
outstanding. No compilation or CI was initiated.

Audit: lean/FiniteJetCertificateAudit.lean.
