# Publication source and witness replay — items 43 and 53

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/verify_publication_source_witnesses.mjs` → [`docs/publication-reproduction/source/verification/verify_publication_source_witnesses.mjs.txt`](publication-reproduction/source/verification/verify_publication_source_witnesses.mjs.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

Reviewed source: `9b9ac519198bc8866fd0d0f3f3a048b069e395c2`.

## New executed independent checks

* Moran–Schwartz–Yuan, arXiv:2602.13171v1, Appendix A: all 48 ordered triples were independently transcribed from the author-published HTML, scaled by (2,2,8), and matched literally to the production Lean table after transposing the third matrix. All 2,304 coefficients and 4,096 integer tensor equations pass. The untransposed negative control has 384 coefficient mismatches and 96 tensor mismatches. This closes the specific publisher-level correspondence for this table, not the Agarwal archive.
* All six original binary mod-4 obstruction witnesses are independently regenerated from the actual ordered Lean coefficient tables. The replay constructs the integer half-residual and binary Jacobian afresh, eliminates equations in original order with exact bit-vector operations, and takes the first separating dependency. It separately computes the ordered column-space remainder. All six regenerated supports and projections match the original `verification/hensel-witnesses.json`; all six supports also match the literal Lean masks. 13536 Jacobian-column pairings and 24576 tensor equations are checked. No stored witness is used to discover a separating dependency.

The numeric source transcription is in `verification/moran_schwartz_yuan_appendix_a.txt`. It retains the author's cyclic matrix order: each line has three 4-by-4 matrices (four rows per matrix); digits 0–9 and A denote 0–10, a–j denote -1 through -10. The denominators are 2, 2, 8. Attribution: Yoav Moran, Oded Schwartz and Shuncheng Yuan, *Complex to Rational Fast Matrix Multiplication*, https://arxiv.org/html/2602.13171v1#A1, CC BY-SA 4.0 (https://creativecommons.org/licenses/by-sa/4.0/). Numeric transcription/denominator encoding, no textual content copied.

Reproduce: `node verification/verify_publication_source_witnesses.mjs`. See `verification/publication_source_witness_replay_receipt.json` for exact input blobs and counts. The arithmetic functions were executed on retrieved blobs; the checkout CLI wrapper itself was not run. No Lean, CI, or paid compute was initiated.

## Remaining strict scope

Items 43 and 53 are not declared globally complete by this receipt. The original Agarwal ZIP (DOI 10.5281/zenodo.22684265) and its two source JSON members remain inaccessible in this execution; the original publisher ZIP pinned for Tomar remains distinct from the authenticated published representative tables. The exhaustive publication coefficient and historical witness inventory must be reconciled with the existing scoped receipts. Witness/support/gauge choices that are legitimate inputs must be documented separately from their determined coefficients and exact verification. No invented authentication or rerun of historical archives is claimed. Item 3 is explicitly outside this work.
