# Supplementary reproduction sources

The mathematical publication certificates live in the active Lean tree. This
directory preserves the auxiliary source programs introduced during publication
preparation, separate from the mathematical build. They are intentionally
stored as inert `.txt` files and are not invoked by Lean.

- Source revision: [`9559236a6a288dde5d0177355fbd4475b98a1725`](https://github.com/edsonphx/brent-47-48-schemes/tree/9559236a6a288dde5d0177355fbd4475b98a1725)
- Source archive: [manifest.json](manifest.json)
- Files preserved: 53
- Exact source bytes: 406876
- The manifest records each original path, archival path, Git blob identity,
  byte length and original Git file mode. All historical receipts and
  coefficient data are retained unchanged.

## Reproducing a historical calculation

Historical documentation and receipts refer to the original executable paths
and pinned revisions. Those paths remain accessible in Git history. To use the
pre-archive layout, create a **separate** worktree from the pinned revision:

```sh
git worktree add --detach ../dps48-reproduction 9559236a6a288dde5d0177355fbd4475b98a1725
```

Use the receipt-specific pinned revision instead when it differs. Run only the
documented reproduction commands in that separate worktree, with the original
authenticated inputs and required tools. Do not restore these auxiliary
programs into the active mathematical source tree or replace the compilation
cache. Archiving does not execute a reproducer, authenticate an external
input, or constitute a kernel or axiom acceptance receipt.

The build infrastructure remains unchanged, including the active Lean
inventory and its tests. The two archived utilities previously placed under
`lean/ci/` were an opt-in naming migration and an independent minor replay,
not workflow entrypoints. Pre-existing auxiliary programs outside the scope
of the publication additions are unchanged.
