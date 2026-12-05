# SYMMETRY_CLASSIFICATION singleton exact ranks

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/symmetry_classification_rank_codegen.mjs` → [`docs/publication-reproduction/source/verification/symmetry_classification_rank_codegen.mjs.txt`](publication-reproduction/source/verification/symmetry_classification_rank_codegen.mjs.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

## Scope and independent receipts

The three non-DPS48 representatives now have explicit exact integer kernel
certificates. The original stored scales are 512 (LWH at 1), 128 (Agarwal
D(2)) and 1024 (Agarwal replacement). All ranks are in the original ordered
2304 factor coordinates and all 4096 tensor equations.

| Representative | Exact transverse vectors | Saturation steps at 3 | Combined kernel rank F3 | Jacobian rank F3 | Packed Jacobian elimination operations |
|---|---:|---:|---:|---:|---:|
| LWH D(1) | 10 | 0 | 151 | 2153 | 332093 |
| Agarwal D(2) | 10 | 9 | 151 | 2153 | 348423 |
| Agarwal replacement | 10 | 12 | 151 | 2153 | 373713 |

The first reconstruction used prime 67108859. The second and third
representatives required CRT with the additional prime 67108837. Every
reconstructed vector was checked against all 4096 integer Jacobian
equations. The saturated vectors were rechecked over the integers
(another 122880 products), and their union with 141 genuine orbit
generators has rank 151 modulo three for each representative.

The data are in verification/symmetry-classification-singleton-kernel-witnesses.json and
verification/symmetry-classification-saturated-kernel-witnesses.json. The pure JS generator
and Node runner are verification/symmetry_classification_rank_codegen.mjs and
verification/symmetry_classification_rank_generate.mjs.

This proves the rational ranks mathematically: a modular minor gives
rank >=2153, while 151 independent exact rational kernel vectors give
rank <=2153. The orbit rank is >=141 by the selected genuine generators,
and <=141 by the three independent scalar gauge directions. The
18-member DPS48 class has the same ranks by explicit symmetry transport.
No implication from a modular zero to an integer zero is used.

## Lean declaration candidates

- Rank/Soundness: actual integral Jacobian, exact product soundness,
  rank_rat_ge_mod3, integral_jacobian_rank_rat, normalized_jacobian_rank.
- Rank/{LwhOne,AgarwalTwo,AgarwalReplacement}/Products: exact_kernel.
  The 30 transverse products are split into small independent integer
  decisions (256 equations per declaration), without native_decide.
- Each singleton's JacData, KerData, JacSteps and KerSteps use explicit
  packed reduced rows and operations; ExactRank composes checked trace
  rank and exact integer product.
- Rank/Orbit and each singleton's OrbitRank: orbit rank 141, scalar
  kernel dimension 3, actual rational/ternary solutions, raw data binding.
- SymmetryClassificationSingletonRankAudit.lean lists the axiom audit targets.

These are source candidates, not Lean kernel receipts. No kernel build
has been run on the detached commits. The generated data add about
15.2 MB of packed rank witnesses, and source checks are bounded rather
than a single global elimination. Peak kernel RAM and acceptance remain
unmeasured. No existing files in the shared proof registry, infrastructure,
release, workflow, or cache are altered.

## Remaining

Formal derivative/rank transport for the 18 equivalent presentations,
chart membership at the literal manuscript parameters, and exhaustive
authenticated Kauers catalogues remain open in the Lean audit. The
mathematical rank conclusion is stronger than the manuscript's all-21
modular-rank statement; it must not be marked kernel-accepted before
actual receipts. BOSS alone integrates the detached candidate chain.
