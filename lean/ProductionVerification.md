# Agent 6 production audit
Owner authorized compilation in this conversation. This isolated branch is based on 99f2216b5cdb3e3eec62d616dd9560d229b807ab.
No local Lean/Lake/Elan available; local git ls-remote failed DNS. CI is intended as the isolated build environment. No build success is asserted.
## Reproduce
Use a clean checkout of the exact audited commit. From lean/: lake update; lake exe cache get; lake build. Verify Lean 4.29.1 and Mathlib checkout 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Preserve the resolved manifest, version output, exit status, resource usage, logs. Commit a reviewed dependency manifest before release; the baseline did not track it. Elan v4.1.2 pinned by tag, archive hash recorded not preapproved; runner image is not immutable.
From root, python3 lean/ci/source_audit.py receipts/source-audit.json --strict. This lexical approximation records import graph, closure, candidate duplicate declarations and risky tactics; it cannot establish theorem dependencies or distinguish abandoned modules, and external import resolution requires Lean. Review false positives.
## Gates
- [ ] Full static report reviewed.
- [ ] Clean default Lake build, explicit public module compilation.
- [ ] Actual rational rank/tangent, binary local dimension, conditional frontier and integral normal elimination axiom receipts.
- [ ] Unconditional receiving and dimension theorem exported by Agent 5; exact release API checked. Proposed name for receiving: Brent.Paper2.dps48_receiving_compatible. Coordinate changes to the audit when public module is finalized.
- [ ] Integral completion and special-fiber declarations audited when available.
- [ ] Reject unapproved axioms (only propext, Classical.choice, Quot.sound allowed). Native evaluation requires separate trust review.
- [ ] Reviewed committed transitive dependency lock and clean release-gate run at exact SHA.
- [ ] Preserve Python/manuscript CI; do not tag until all release checks pass.
The baseline audit is conditional and cannot establish unconditional dimension. A successful baseline build alone is not release acceptance.
