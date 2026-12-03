# Bounded projected-certificate profiling

`profile_projected.py` compiles one coordinate or one supplied certificate
module with the project's exact Lean 4.29.1 executable. It uses existing
`.olean` files only. It does not invoke Lake, build prerequisites, fetch a
cache, or download a toolchain.

From the repository root, after the relevant imports have been built:

```sh
python3 lean/scripts/profile_projected.py \
  --lean /path/to/lean-4.29.1-linux/bin/lean \
  --coordinate 0,0,0 --variant original \
  --timeout 30 --memory-mib 2048 \
  --output /tmp/projected-original-000
```

`--variant cached-unbound` replaces arithmetic normalization with the
projected cached-key evaluator while retaining the original archive data.
This isolates one optimization; it does **not** measure the fully bound
literal-certificate path. To measure that path, provide its concrete
certificate source using `--source lean/Brent/.../Coordinate000.lean`.
`--project-root` defaults to this script's parent Lean project. A supplied
source outside that directory is compiled as a standalone module rooted at
its own directory. `--compiled-root` can select another checkout's existing
`.lake` import directories. The caller must ensure these compiled imports
correspond to the intended source revision; this harness does not rebuild
or independently recheck imported dependencies.

Each run requires a new output directory and retains the exact generated
source, compiler output, compiled certificate when successful, and
`result.json`. The JSON records:

- Lean version, source and manifest hashes, and source/compiled checkout
  commits.
- The command and import search path, coordinate or source selection,
  wall deadline and memory limits.
- Wall time, child user/system CPU time, and Linux `wait4` peak RSS in KiB.
- Source, `.olean`, and `.ilean` byte counts; absent outputs are `null`.
- Success, wall timeout, missing prebuilt dependency, or compilation error.

The compiler uses one thread. A process-group wall deadline and CPU limit
bound each run; Lean receives `-M`, and the OS address-space ceiling is twice
that memory budget. Memory and import costs remain part of the measurement.
Certificate sizes exclude already compiled imports. A timeout is a censored
measurement, not a completed-check runtime or evidence that the identity is
false. Compare completed runs at the same bounds and import revision.

## Arithmetic trace and optimization boundary

The unchanged `projectedCheck` multiplies the archive target denominator by
an ambient residual and compares this with the common ambient denominator
times the archive target numerator. Source `numeratorAt` and `denominatorAt`
parse factor indices, then expand by a left fold of normalized Cartesian
sparse multiplication. Repeating coordinates can therefore repeat both
dictionary parsing and denominator expansion unless these values have
separate proved bindings.

The ambient residual first constructs its common denominator, then a sum
of 32 outer-product triples. Every multiplication normalizes the full
Cartesian term list. The original sorter recomputes each monomial's
six-coordinate base-64 key during comparisons. After sorting, `collapse`
compares full exponent functions and combines rational coefficients.
The `SparseExpression` cached-key sorter computes keys once per input
term and has an exact equality theorem to the original stable sorter.
This equality does not require keys to be injective.

`Ambient/ProjectedEval.lean` reuses that proved sorter in projected-only
normalization, multiplication, subtraction, residual evaluation, and final
checks. Its lemmas preserve **exact sparse-list and Boolean equality**,
including factor order, stable ordering, zero-scalar behavior and the final
checker's two normalizations. The generic residual API accepts a common
denominator and a `32 × 3 × 8` table of projected outer entries, with exact
binding premises. It therefore supports separately certified literal reuse
without changing any original mathematical definition or arithmetic
instance. Its source-expansion helpers are optional; archive literal
bindings may remove that expansion from coordinate checks entirely.

Cached keys reduce repeated key evaluation; certified literal reuse removes
repeated source/basis expansion. These are algorithmic observations, not
speedup measurements. Use bounded Lean runs to determine the actual effect.
