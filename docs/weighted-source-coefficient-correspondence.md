# Exact weighted source correspondence

Item 47: the remaining weighted-skew source comparison was executed
independently on the authenticated original archives. No archived driver
was executed. The arithmetic decomposes the actual donor/receiver
products into source-only matrix products and graph-only rational
multipliers, grouping by powers of s and r. Each group is an exact
QQ[A,T,z,w] coefficient-dictionary equality, after clearing the graph
denominator. No specialization is used to infer a full-field identity.

The comparison retains the exact physical signs, receiver pairing,
omega, scalar c_g, source denominator D, six skew entries and the
332-term eta denominator. It proves all 16 matrix entries of

    64 A cgDen D^2 weighted = etaDen D (diag * skew * diag).

The factor xN = -cgDen is essential. All 228 grouped
coefficient obligations passed. The smallest common graph denominator
has one term; the largest has 44. There were no arithmetic mismatches.
The old single-box approach was abandoned due to runtime; the separated
comparison is exact and independently completed.

The source-level Lean theorem publication_weighted_source reuses
weighted_binding and supplies the actual generic denominator proof.
WeightedSourcePublicationAudit.lean records focused axiom entrypoints.
The executable reproducer has the same arithmetic as the executed
calculation, plus archive authentication, optional checkout pin checks
and receipt output. The exact archive/member hashes and reviewed Lean
blobs were checked separately in this session; the convenience wrapper
itself has not been run from a full checkout here.

This resolves the specifically outstanding weighted-skew coefficient
correspondence, complementing nonlinear-source-coefficient-binding.md
and the existing cubic and donor correction identities. The external
replay does not certify Lean elaboration or replace a kernel proof.
No Lean build, CI or Cloud job was requested. Items 3, 43 and 53 still
require their exhaustive catalogue, full coefficient inventory and
upstream regeneration coverage; do not conflate this result with
complete publication acceptance.
