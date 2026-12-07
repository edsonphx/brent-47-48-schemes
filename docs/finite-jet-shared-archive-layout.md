# Finite jet certificate — shared row selection and total archive access

Previously the chunk decoder selected the original archive row for each
of six chunks, repeating the support and weight setup. The replay now
caches the six-word packed row reference once per nonzero monomial and
shares its support and weights across all six chunks. The zero-word
skipping improvement is retained, as are the exact equivalence proofs.

Per nonzero higher-order monomial, archive block/row selections drop
from six to one in the evaluator's dataflow. Chunk-word accesses remain
six; digit decoding and tensor entries are unchanged. Actual kernel
sharing, compilation time and RSS are not measured.

ArchiveAccessAudit derives literal row and word presence at every
higher-degree coefficient index from the existing 65 layout checks,
including final short blocks. It exposes the exact storage bound and
absence of an out-of-bounds default. This is internal layout verification,
not independent authentication of external archive bytes.

The original publication theorem, data blocks, node certificates,
convolution optimization and signed-radix soundness are unchanged.
Audit: lean/FiniteJetCertificateAudit.lean.
No Lean compilation, CI or cloud execution was initiated.
