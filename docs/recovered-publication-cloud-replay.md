# Cloud handoff: recovered original publication evidence (43, 53)

No changes to Lean modules, scheduler, workflow configuration or cache. No job dispatch. This is an opt-in arithmetic/reconciliation driver, not a new proof.

## New source-level result

All eight original point arrays from the definitive publication bundle match the current active Lean literal tables at `6563adb613ee83946e0981a7462ee69f78288fbc`. The canonical digest comparison covers 18,144 signed coefficients in their original term/mode/entry order, including all 48 chunks and their assembly order in the alternate DPS48 presentation. The byte identity of the recovered input NPZ and the repository's original input blob is pinned. The historical integral chart has 2,153 selected equations, 2,153 dependent coordinates and 151 free coordinates; its exact selected minor need not be the same witness used by the present Lean rank proof. The new binding verifier checks this distinction.

## Execute on the existing Cloud machine only when resources are allocated

Transfer the original `Brent_47_48_publication_definitive.zip` (208,875,942 bytes) unchanged to an operator-selected path accessible on that machine. It includes the twelve original arithmetic ZIPs and the additional upstream ZIP. Do not copy the large bundle into Git, the Lean cache or a build directory. SHA-256: `ae3efdd034d3ead6f5f632f2a5f6ced05bc2a12670dba865385fac7b91a41992`.

Requirements: Python >=3.11, NumPy, SymPy, Node.js, C++17, OpenMP, GMP, Bash, tar, unzip, sha256sum. Run from an existing checkout containing the runner commit; specify an exact Git commit and a new scratch path **outside** the checkout. Default invocation prints a plan and does not run arithmetic.

```bash
REV=$(git rev-parse HEAD)
BUNDLE=/path/to/Brent_47_48_publication_definitive.zip
OUT=/path/to/isolated/new-publication-replay
# Read-only plan, with no job launch:
python3 verification/replay_recovered_publication.py \
  --revision "$REV" --bundle "$BUNDLE" --out "$OUT" --jobs 4
# Only after the operator has allocated resources:
python3 verification/replay_recovered_publication.py \
  --revision "$REV" --bundle "$BUNDLE" --out "$OUT" --jobs 4 --execute
```

The 4-job example is a conservative arithmetic allocation, not a modification of the Lean worker count. Choose the concurrency within the machine's existing resource budget (maximum 30). The driver snapshots tracked `lean/` and `verification/` from the exact commit into the scratch directory; it does not copy or access .lake, modify the live worktree, run Lean or launch CI. It authenticates the definitive ZIP before extraction. It runs the original full publication verifier (20 arithmetic stages, upstream replay, integral and binary checks), source bindings, current independent upstream coefficients in disjoint ranges, restricted charts, stationary support, catalogue gauges and finite jets through degree six. The current source scripts, rather than their historical execution receipts, are used.

Profiles `binding`, `independent`, `historical` allow separate scoped runs in distinct new output directories. They never imply the complete plan passed. Stage logs and per-stage exit codes are preserved; downstream finite-jet stages are blocked if prerequisite generation fails. The original historical wrapper has its own arithmetic-stage resume support; the new driver deliberately requires a new scratch directory to avoid accepting stale results. No automatic retry or job scheduling is performed. A completed historical receipt is distinct from independently regenerating the original witness choices.

## Acceptance boundary

The new runner and Python binding wrapper are supplied as code and have not been executed end-to-end. The source-level table digest comparisons were actually performed and their pinned results are recorded separately. No arithmetic or Lean build was run by this checkpoint. Item 43 still requires exhaustive binding of remaining marked/reference/normal witnesses to present Lean declarations, beyond the eight point arrays and previous scoped bindings. Item 53 still requires returned exact-head execution results and a full coverage reconciliation, not merely a successful runner exit. Items 54–56 remain separate kernel/axiom/publication gates. The Cloud connector currently available in the chat is logging-only; the bundle has not been transferred to the Cloud machine by this change.
