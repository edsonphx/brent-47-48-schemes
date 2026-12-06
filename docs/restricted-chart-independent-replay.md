# Independent replay of rational restricted charts and tangent

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/replay_restricted_chart_certificates.mjs` → [`docs/publication-reproduction/source/verification/replay_restricted_chart_certificates.mjs.txt`](publication-reproduction/source/verification/replay_restricted_chart_certificates.mjs.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

Manuscript lines 168–337, pinned paper.tex blob 30fcf2f7595c13571d9ebb1dfef263cc47f74bbd.
Reviewed PR revision 0d1fa98b011ed1d53f661c40aa8e41ec3437bea1.

The original Laurent array was decoded directly from its NPY bytes and the four original rational chart JSON arrays were evaluated with exact BigInt arithmetic. The original two marked tensors and all four anchored polynomial identities were checked without invoking the historical Python verifier. The cleared tensor polynomial has degree at most three times the actual maximum factor numerator/denominator degree. The 16, 40, 34 and 16 nodes thus certify the full univariate identity, including the original factor-scale convention, not a finite-grid inference without a degree bound. All 434,176 chart tensor coordinates and 9,216 anchoring coordinates passed.

The six additive superpositions reproduce exactly the historical first nonzero coordinates and residual counts (4096, 4096, 3992, 4096, 3960, 3360). Sparse exact modular column elimination from the evaluated factors gives all eight restricted marked ranks 551 modulo 3 and all twelve off-diagonal ranks 552 modulo 101, with no use of the stored pivot witnesses to determine these ranks.

The affine external witness has 442 coefficient pairs and exactly the manuscript's sixteen external terms. The full differential polynomial is evaluated by direct coefficient multiplication (all six degrees 0–5, 24,576 coefficients), rather than six sampled evaluations. Its specializations at 2 and 1/4 match the stored original witnesses with their prescribed scales and all 8,192 marked differential coordinates vanish.

Reproduce with `node verification/replay_restricted_chart_certificates.mjs CHECKOUT`. The arithmetic body was executed independently on retrieved Git blobs, whose exact hashes are checked by the checkout wrapper. The wrapper itself was not separately run.

This supplies new executed arithmetic evidence for items 7, 20, 22–24 and parts of 9, 43 and 53. It does not independently discover the chosen chart parametrizations, regenerate the stationary-quartet covers, prove geometric closure or orbit openness, or replace the separate formal proof candidates and kernel gates. The determined external tangent coefficients have their own independent regeneration receipt. No existing source or cache was changed.
