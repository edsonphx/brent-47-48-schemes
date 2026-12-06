# Finite jet certificate — chunk-local original archive replay

The old evaluator looks up a packed archive word independently for
each coordinate of each nonzero-weight monomial. The new evaluator
selects the word once per 384-coordinate chunk, streams its exact
zigzag digits from low to high, and reuses the decoded chunk in all
coordinate sums. The logical archive lookup count per active higher
row falls from 2304 to 6. This is a 384x reduction in lookup requests
in the evaluator's dataflow, not a measured kernel reduction or RSS
claim. The total number of decoded digits is unchanged. Kernel sharing
and allocation of intermediate arrays must still be measured.

The bridge theorem archiveReplayRows_eq proves equality of the full
node factor accessor with the original evaluator for every coefficient
table satisfying the literal archive accessor binding. Zero-weight
rows may be omitted even if present in the plan, because their
contribution is exactly zero. Every degree and original tensor
coordinate remains covered. Existing tight packing and convolution
cache are unchanged. The 65 original archive blocks and all 5005
node certificates are untouched.

Audit entrypoint: lean/FiniteJetCertificateAudit.lean.
No Lean compilation, CI or paid cloud job was initiated. Source
elaboration, kernel acceptance and performance measurements remain
outstanding.
