# Sixth-order jet certificates: exact shared homogeneous convolution

The positive-degree checker now uses the same seven V-W convolution
coefficients for every output degree. The coefficients are constructed
from the actual node-local packed factors; no new archive or oracle is
used. The degree-pair filter is materialized once per degree.

For each summand and each of the 5,005 nodes:

| Arithmetic operation | Original dense products | Grouped U | Shared V-W and grouped U |
|---|---:|---:|---:|
| V-W products or first triple product | 83 | 83 | 28 |
| Remaining packed products | 83 | 27 | 27 |
| Total | 166 | 110 | 55 |

Counts are upper bounds on the number of packed multiplications for
positive total degrees 1..6, excluding packing, node evaluation, and
symbolic verification. Zero skipping can reduce them further. The
shared table contains 7*48 = 336 V-W coefficients per node. The
60-bit radix and its checked degree-specific bounds remain unchanged.

The exact proof interface is:
* packedVWRows_getD: materialized convolution values.
* degreePairs_sub / degreePairs_empty: exact degree arithmetic.
* cachedVW_eq: cached values equal the old pair sum.
* packedTensorWithVW_eq: cached contraction equals the old contraction.
* positiveConvolutionCheck_sound: every positive degree retains its exact zero.

The existing checkNode_sound and independent_sixth_order_certificate
statements are unchanged. The dedicated JetCertificateFiniteCertificateAudit
includes these dependencies. No archive data, original interpolation
nodes, tensor entries, or mathematical premises have been replaced.

No Lean build, CI dispatch, or measured time/RSS result is claimed.
The next frozen-head kernel run must verify the implementation.
