# Proof and release obligations

Source integration commit: [`d634b7fc7df74dc5d24ad2c17f7d6c4f884bd1f3`](https://github.com/edsonphx/brent-47-48-schemes/commit/d634b7fc7df74dc5d24ad2c17f7d6c4f884bd1f3).

## Mathematical obligations identified by this integration

No additional missing mathematical proof was identified in the integrated source or the reviewed actual-source dependency chain. This is a source-review conclusion. The integration has not been elaborated or accepted by the Lean kernel.

The audit specifically reconciled old comments about detached modular certificates and the full 3×3 `hb` binding interfaces:

- [`RelativeVerticalRank.actual_vertical_nonzero`](https://github.com/edsonphx/brent-47-48-schemes/blob/d634b7fc7df74dc5d24ad2c17f7d6c4f884bd1f3/lean/Brent/Paper2/Residual/RelativeVerticalRank.lean) proves the actual characteristic-zero physical Jacobian determinant nonzero using the exact first pivot and a denominator-safe 2×2 block certificate, without a compatibility or `hb` premise. The current file was already represented at commit `5fbae6d7a57d2db685fa665afe0e2b7afcff1290`.
- [`RelativeSourceSections.actual_vertical_unit`](https://github.com/edsonphx/brent-47-48-schemes/blob/d634b7fc7df74dc5d24ad2c17f7d6c4f884bd1f3/lean/Brent/Paper2/Residual/RelativeSourceSections.lean) transports that result to the actual chart. Its exact current file commit is `b31f2d7e1b1741db37bdb45522343107396eb088`.
- [`DPS48Closure.dps48_receiving_compatible`](https://github.com/edsonphx/brent-47-48-schemes/blob/d634b7fc7df74dc5d24ad2c17f7d6c4f884bd1f3/lean/Brent/Paper2/DPS48Closure.lean) supplies receiving compatibility without a compatibility premise, using the actual cross and odd closure theorems. Its exact current file commit is `05dc5279ae085491e74017cec288695fd5c82861`.
- [`ActualPhysicalClosure.aggregate_compatible_of_receiving`](https://github.com/edsonphx/brent-47-48-schemes/blob/d634b7fc7df74dc5d24ad2c17f7d6c4f884bd1f3/lean/Brent/Paper2/Residual/ActualPhysicalClosure.lean) supplies the aggregate compatibility needed by the actual-source route. Its exact current file commit is `a0b88dcaffc672420aab8d1b5c9172d186d41a15`.

The older `vertical_unit_of_binding` and `physicalJac_nonzero` helpers retain their explicit full-matrix hypotheses. Those are conditional general interfaces; the actual-source determinant proof uses the reduced certificate above. The modular-only scope statements in `AnchorGeometryAxiomAudit` and `ActualAnchorVertical` remain accurate for those individual modules.

## Open release checks

1. Elaborate and kernel-check the integrated source and all changed transitive dependencies with the pinned toolchain and dependency manifest.
2. Run the registered axiom, source, dependency and production naming gates on the exact release candidate. Require the existing complete axiom receipts and unchanged allowlist.
3. Establish execution/resource behavior for the reorganized certificate families. Static source and import checks do not establish time or memory bounds.
4. If any historical verification recipe is reused, review its exact source/dependency pins for that release and obtain fresh receipts. Archived recipes and the preserved failed historical repair report are not acceptance evidence for this integration.

No `sorry`, `admit`, `native_decide`, or new axiom was introduced to close a proof. No Lean, Lake, CI, Cloud Batch, generator or proof-dependent helper was executed. The production trust and naming gate body, axiom receipt checker, toolchain and dependency pins are preserved.

See [machine-readable obligation evidence](proof-obligations.json), [source review](source-review.json), and [independent provenance audit](ledger-review.json).
