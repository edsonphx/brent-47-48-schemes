# GENERIC_RESTRICTED: bounded kernel replay checkpoints

All twelve off-diagonal chart/support certificates retain the original 552 entries of each of four witness tables (variables, equations, rows, operations) in lookup chunks of at most 64 entries. Full rowWords and opWords compatibility arrays remain available; the replay accesses the selected chunk directly. Each certificate retains its original 69 eight-row kernel decisions, now in five separately cacheable modules (at most 16 decisions per module). The original checker, determinant conclusions, operation decoder and source binding are preserved.

The source refactor is intended to reduce repeated large literal lookups and per-process replay retention. These are structural improvements, not measured runtime or RSS reductions. No Lean compilation or CI is requested for this change. Kernel acceptance and cold-run benchmarking remain outstanding. Parallel memory scheduling must still be considered at a later build.
