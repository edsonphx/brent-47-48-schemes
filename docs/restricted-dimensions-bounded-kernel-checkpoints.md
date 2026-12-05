# RESTRICTED_DIMENSIONS kernel performance checkpoint

This PR-only refactor partitions all eight restricted Jacobian witnesses into 64-entry lookup tables and separates the original eight-row replay theorems into five modules per mark. Pivot and coverage checks are also split into 64-index decisions. The original exact rank propositions, all 551 entries of each of the six witness fields, earlier-row checks, characteristic-zero transfer and kernel trust boundary are retained. There is no native_decide, axiom, or external proof oracle introduced.

The largest step shard contains sixteen existing eight-row decisions (128 row evaluations, compared with 69 decisions in a single previous module). This is a checkpoint/granularity improvement, not a measured RSS or wall-clock speedup. The lookup path now selects the relevant chunk before accessing its array. Parallel scheduling must still respect available memory.

Focused validation: from lean/, run `lake build Brent.Paper2.RestrictedDimensions.RankUpper` and the existing `RestrictedDimensionsPublicationAudit` through the normal CI audit procedure. Compare per-process RSS and elapsed time for cold runs against the previous head; retain the normal axiom whitelist. No release, existing base module or cache setting is changed.
