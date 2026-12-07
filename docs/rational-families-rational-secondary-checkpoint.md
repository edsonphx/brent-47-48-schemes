# RATIONAL_FAMILIES — rational secondary theorem checkpoint

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/rational_families_transport.py` → [`docs/publication-reproduction/source/verification/rational_families_transport.py.txt`](publication-reproduction/source/verification/rational_families_transport.py.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

Base source revision: `62065d53d123d6bea1d389a2ffc6d66b82860d57`.
All declarations below are in `Brent.Paper2.Early.RationalFamilies`. This is a
candidate source implementation, not a kernel receipt.

## Exact data and independent mathematics

Independent arbitrary-precision arithmetic was executed on the published
Laurent and four rational coefficient arrays. All 20,480 tensor coordinate
coefficient identities passed (bounds 6,15,39,33,15). All four h=0 anchors
agree with D(2). Exact Laurent matrix multiplication established all 2,304
selected factor-coordinate identities for the normalized transports.
For chart 2 the correction on I1 is (1,t/2,2/t); for chart 3 on I4 it is
(1,2/t,t/2); elsewhere it is (1,1,1). These corrections preserve each
summand tensor and make h=0 exactly D(t), not just a rescaled point.

Independent exact determinant interpolation on the actual generated
16x16 numerator matrices used bounds 16 or 32, i.e. 17 or 33 integer
nodes. The determinants of the rational maps in Brent input/input/output
order are:

| Chart | first | second | third |
|---|---|---|---|
| 1 | 1 | (t/2)^4 | (2/t)^4 |
| 2 | 1 | 1 | 1 |
| 3 | 1 | (t/2)^8 | (2/t)^4 |
| 4 | 1 | (t/2)^4 | 1 |

They are Laurent units for t != 0. All maps use the published frames,
with output-mode transpose undone. The independent Python replay
`verification/rational_families_transport.py` is supplied for reproduction;
the independent executed checks for this checkpoint used BigInt arithmetic,
not a local Python/Lean run.

## Declarations and status

| Audit | Source and declaration | Status |
|---|---|---|
| 13, 20 | Lwh.solves; Chart1.solves through Chart4.solves; Surface1.solves through Surface4.solves | Actual source coefficient and transport checks; kernel pending |
| 13, 20 | Surface1.chart_zero through Surface4.chart_zero; Surface1.surface_zero through Surface4.surface_zero | Factorwise exact anchors; kernel pending |
| 13, 20 | solves_surface; anchorFactor; fixedFactor; zeroAnchorFactor | Generic soundness; kernel pending |
| 5, 6 | Early.Invariants, Early.LwhInvariants; actual determinant/trace/wedge and valuation arc obligations | Open; map invertibility alone is not boundary exclusion |
| 7, 9 | rank 551, restricted dimension 25, orbit-saturated 143, transverse rank 146 | Open |
| 21 | minimum external support 16 and attainment | Open |
| 22–24 | Early.Superposition, dps48_superposition.py; rank 552 is off-diagonal and differs from rank 551 | Open in Lean |
| 8, 46 | dps48-jets-Q.npz; independent degree-six ten-variable jet and truncated local ring | Open |
| 10, 25, 26 | Catalogue18 equivalences; 4-class separation and parameter involutions | Open |
| 16 | rational table / field-specific rank obligations | Open |
| 45 | restricted orbit geometry | Open |

Agarwal's original and replacement tables remain open in Lean. No
geometric conclusion is asserted before its actual hypotheses are checked.
The four new audit groups target individual surfaces using the existing
candidate workflow; no workflow, Lake configuration, main, release, or
Cloud infrastructure was edited. Kernel and axiom receipts must be read
from the exact candidate revision before acceptance. The proof sources
have not been elaborated locally because Lean and Lake are unavailable.

Reproduction (from repository root):
```sh
python3 verification/rational_families_transport.py
cd lean
lake build +Brent.Paper2.Early.RationalFamilies.Surface1
lake env lean -s 65536 RationalFamiliesSurface1Audit.lean
```
Repeat the last two commands separately for Surface2, Surface3, Surface4.
