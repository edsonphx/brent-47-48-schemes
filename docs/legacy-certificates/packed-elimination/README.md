# Historical packed elimination replay

These are byte-identical archived sources from commit `bea068ed3d75ac5da5940726f60b60d58369305f`.
The `.lean.txt` suffix is deliberate: neither an indiscriminate `find -name '*.lean'`
nor Lake can discover them as active Lean modules. The manifest records every
original path, exact Git blob and byte length. The historical proof route
remains available at the pinned commit; do not restore files into the active
checkout. Use a separate worktree at the pinned commit for historical replay.

The current public binary and DPS48 rank theorems use checked sparse packed
right inverses and algebraic rank upper bounds. Binary mod-4 non-membership
uses exact checked dual obstructions. The active Jacobian audit checks these
replacement theorems and the unchanged integral kernel statements, rather
than requiring legacy trace replay. Generic packed arithmetic, the shared
block lemmas, and all unrelated rank certificates remain active.

Before enumerating targets, run from repository root:

```sh
python3 lean/ci/active_lean_targets.py --check
python3 lean/ci/active_lean_targets.py --modules
# or --paths, for a source-path scheduler
```

The preflight rejects restored legacy source files, altered archive blobs,
and any active import of a retired module, including untracked worktree
sources. It does not invoke the compiler, clear any cache, or claim kernel
acceptance. The staged build invokes it before scheduling.
