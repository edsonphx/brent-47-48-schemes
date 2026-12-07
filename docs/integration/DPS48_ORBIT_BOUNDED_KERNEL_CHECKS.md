# DPS48 bounded Orbit and Rank verification candidate

Base: fd7e2e7f4ae5711706ce37ae2defd2b77b018a43.

All six binary Orbit witnesses independently replayed against the original factor tables using arbitrary-precision integer arithmetic: 852 row identities, 834 pivots, 852 coverage entries and 828 adjacent ordering checks passed. Replay operations: AT47 250, KM47 379, C3 308, C4 339, C5 308, Gamma47B 304 (total 1888, largest single row 108 operations).

The original witness entries, original coefficient definitions, public check statements and rank soundness theorem are retained. Source binding is split into six 376-coordinate chunks per row, reassembled using a shared algebraic lemma; each row replay is then checked separately. Witness lookup selects eight entries. Six row-check modules per family contain at most 24 rows each. Pivot, cover and order decisions contain eight indices. Async elaboration is disabled. Seven Rank Steps modules now use eight-row closed decisions assembled into the existing 64-row block interfaces. Existing Rank witness bytes and shared base modules are unchanged.

BinaryLift inspection: PR #228 already transports all old row-step proofs and checks only the new residual row. Its pivot, cover and order still use 64-index checks; algebraic transport of those checks is not implemented here. The separate ternary Orbit DPS48Checks raw-binding equality and its full-trace checks remain unchanged and are potential subsequent hotspots. No claim of full elimination of downstream memory risk.

Validation: independent binary witness replay passed. Lean and its dependencies are unavailable locally, and network cloning is unavailable. The helper lemmas and generated proof scripts have not been elaborated. Peak RSS has not been measured. Treat this as a draft candidate, not a kernel-certified build. Review and run targeted kernel checks before another paid release. No Cloud dispatch, infrastructure change, cache deletion or release ref change requested. Development PR CI may be queued by GitHub; commits carry skip-ci markers.
