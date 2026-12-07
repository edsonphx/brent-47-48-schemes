# Historical verification recipes

These files preserve the exact source of the former branch-specific verification workflows, runners, and pinned manifests. They are historical candidate recipes, not successful verification receipts for this integration. Their original hashes, fixed compilation-unit inventories, and fail-closed checks are unchanged.

The workflow files are deliberately outside `.github/workflows`. Current source and axiom-audit coverage is registered in `lean/ci/closure_groups.json`, `lean/lakefile.toml`, `lean/Brent.lean`, and `lean/BrentAxiomAudit.lean`. Compilation belongs to the separate release workflow. No archived or current runner was executed during this source integration.

Do not use an archived acceptance claim or old source pin as evidence about the integrated tree. Reusing one of these exact historical recipes requires its original source snapshot; adapting a recipe to a future release requires a complete reviewed input/dependency inventory and fresh kernel and axiom receipts.
