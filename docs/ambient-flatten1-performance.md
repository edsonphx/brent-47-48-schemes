# Mode-1 ambient flattening certificates

## Mathematical and computational change

The public statement remains exactly:

```lean
theorem flatten1_checks (i j k : Fin 16) : flattenCheck 1 i j k=true
```

The original definitions of `residual`, `flatten1`, `flattenCheck`, `emb`,
and `embDen` remain in their original modules.  The new
`Flatten1Certificate.original_eq` proves equality of the original Boolean
computation and `cachedCheck`.  Its inputs are exact sparse-list equalities
from `Ambient.Certificates.Residual` and `Ambient.Certificates.Data`, together
with the operation equalities in `Ambient.Certificates.Arithmetic`.

This is the bridge required to preserve the Boolean theorem.  Polynomial
denotation equality alone is not used to infer that a Boolean check succeeds.
The complete list data remain bound to the original source expressions by
the shared residual certificates.  A leaf never reconstructs any original
outer product or residual expression: it computes from those list literals.
The leaf checker in `Flatten1.Check` imports literal-only `ResidualData`;
the full original `Residual` and its transport-source dependency chain enter
only through `Flatten1.Interface` in the public assembly.  This separation
also allows a closed-check benchmark before compiling that source-binding
chain; such a benchmark by itself is not verification of the original
`flattenCheck` theorem.

The 2,048 nonpivot coordinates each retain one `kernel_rfl` proof.  The
2,048 pivot coordinates use `pivot_check`, which applies the shared exact
Boolean theorem `pivot_eqCheck` to the mode-1 denominator monomial, a small
exact embedding-submatrix certificate, and the shared residual support
certificates.  It eliminates their closed polynomial multiplications and
normalizations.

A leaf fixes `j` (the coordinate changed by mode 1) and `i`, with sixteen
`k` coordinates.  There are 128 arithmetic leaves and 128 structural
leaves; the latter also contain only `pivot_check` applications, so a build
inventory of every Lean module does not reintroduce the old pivot work.
Nonpivot rows combine sixteen leaves, while pivot rows use the generic
theorem directly.  Sixteen rows form the unchanged public theorem.

## Mode-1 structure

The pivot rows in their original column order are
`[12, 0, 5, 13, 3, 7, 11, 1]`.  Each has one nonzero embedding coefficient,
equal to the mode denominator.  The remaining rows have these exact
nonzero-column sets (zero-based):

| Row `j` | Nonzero columns | Count |
| --- | --- | ---: |
| 2 | 0, 1, 2, 3, 4, 5, 6, 7 | 8 |
| 4 | 0, 2, 3, 4, 5, 6 | 6 |
| 6 | 1, 2, 3, 4, 5, 6, 7 | 7 |
| 8 | 1, 2, 3, 4, 5, 6 | 6 |
| 9 | 2, 3, 7 | 3 |
| 10 | 1, 2, 3, 4, 5, 6, 7 | 7 |
| 14 | 0, 1, 2, 3, 4, 5, 6, 7 | 8 |
| 15 | 4, 5, 6 | 3 |

There are 56 nonzero entries among the 128 embedding entries, including
the eight pivot entries.  The shared `mulEq` operation short-circuits empty
left operands, so zero coefficients do not demand the corresponding
residual argument in a closed reduction.

`flatten1_pivot_identity` separately proves the pivot identities at
polynomial denotation level using the existing `pivot_identity`.  The
Boolean route uses a stronger, explicit bridge: `Canonical.CollisionFree`
ensures equal sorting keys identify equal exponents on the particular
polynomial support.  The shared residual certificate establishes this
condition from a linear adjacent-key check.  Multiplication by the single
denominator monomial preserves it, and `pivot_eqCheck` proves the original
normalization and Boolean check succeed.  Semantic equality alone is never
treated as a successful Boolean certificate.

The structural Boolean extension was written after the user's instruction
to stop builds.  It is **source-reviewed only**.  No new compilation, test,
or benchmark was run for this extension, and the previously measured
literal-check results do not verify it.

## Validation status and bounded commands

The mode-1 generator only emits proof shells and finite-case assembly.  It
does no arithmetic and treats neither Python execution nor external replay
as proof.  Before the structural extension, it was executed successfully,
and an independent source coverage scan found all 4,096 distinct triples
exactly once, sixteen `kernel_rfl` proofs per leaf, and the exact original
public statement.  Its earlier `--check` implementation was tested to make
no writes.  The updated structural generation templates have been reviewed
as source and have not been executed after the no-build instruction.

At the time this mode-specific contribution was prepared, the shared
certificate modules and pinned Lean/Mathlib installation were being
integrated by the coordinator.  **No Lean compilation, elapsed-time
improvement, Lean peak-RSS result, or axiom audit is claimed by this document.**
The integrated PR should record any subsequent measured results separately.

An independent exact rational replay of all 4,096 mode-1 identities between
the shared literal witnesses passed.  The first measured run took 3.518 s
wall time, 3.514 s CPU time, and 69,128 KiB peak RSS with Python 3.12.16.
These figures describe the Python diagnostic, not Lean kernel performance.
The process had a 1 GiB address-space ceiling, an 80-second CPU ceiling and
a 90-second wall deadline.  The checked-in diagnostic JSON records its
witness hash and the most recent replay measurement.

The largest mode-1 intermediate occurs at `(i,j,k) = (4,14,15)`:

| Stage | Exact term count |
| --- | ---: |
| Residual / normalized left side | 287 |
| Largest right-side Cartesian product, column 5 | 1,162 |
| That product after normalization | 604 |
| Concatenated normalized right-side products | 2,169 |
| Right side after normalization | 287 |
| Concatenated subtraction input | 574 |
| Normalized difference | 0 |

The mode has 18,432 zero embedding products and 9,244 nonzero right-side
products.  The other 5,092 right-side products have a nonzero embedding
coefficient and a zero residual.  These counts include all 4,096 identities.
The witness replay checks all six exponents remain below 64 at every
multiplication, so its dictionary aggregation agrees with the checker's
base-64 monomial ordering on these inputs.  This is diagnostic evidence;
the Lean source-binding certificates still have to establish the exact
equalities used by the final theorem.

Reproduce the exact replay from the repository root after generating the
shared witness JSON:

```sh
timeout --signal=TERM --kill-after=10s 90s \
  prlimit --as=1073741824 --cpu=80 -- \
  python3 lean/ci/profile_ambient_flatten1.py ambient-witnesses.json \
    --output docs/benchmarks/ambient-flatten1-replay.json
```

The following commands document future validation; none was run after the
instruction to stop builds and tests.  Regenerate the shells from the
repository root:

```sh
python3 lean/ci/generate_ambient_flatten1.py
```

Verify generated contents and the complete set of row filenames without
writing any file:

```sh
python3 lean/ci/generate_ambient_flatten1.py --check
```

After shared dependencies are available, begin with a single-coordinate
probe.  The common Python runner supports all three modes and measures
wall time, CPU time, peak RSS and termination status without depending on
GNU `time`.  It invokes `lake env lean`, never `lake build`, so dependency
compilation cannot silently turn one probe into a larger build.  Run from
the repository root:

```sh
python3 lean/ci/ambient_flatten2_bench.py --mode 1 --probe 0,0,0 \
  --memory-mib 6144 --cpu-seconds 45 --seconds 60 \
  --output docs/benchmarks/ambient-flatten1-single.json
```

Probe the largest mode-1 identity with the same resource ceilings:

```sh
python3 lean/ci/ambient_flatten2_bench.py --mode 1 --probe 4,14,15 \
  --memory-mib 6144 --cpu-seconds 45 --seconds 60 \
  --output docs/benchmarks/ambient-flatten1-largest.json
```

For a directly comparable original-checker baseline, use `--original` with
the same coordinate and limits.  It requires the original residual imports
to be compiled beforehand.  A failure or timeout is recorded as such and
is not reported as kernel verification:

```sh
python3 lean/ci/ambient_flatten2_bench.py --mode 1 --probe 4,14,15 --original \
  --memory-mib 6144 --cpu-seconds 45 --seconds 60 \
  --output docs/benchmarks/ambient-flatten1-original.json
```

After a single probe establishes safe memory behavior, measure one
sixteen-coordinate leaf.  `--leaf 14,4` fixes `j=14`, `i=4`; `k` varies:

```sh
python3 lean/ci/ambient_flatten2_bench.py --mode 1 --leaf 14,4 \
  --memory-mib 6144 --cpu-seconds 120 --seconds 180 \
  --output docs/benchmarks/ambient-flatten1-leaf.json
```

Use the same pinned toolchain and Mathlib manifest as the integration
branch.  Warm dependency import time, cold dependency compilation, direct
leaf checking, and whole-mode aggregation are different measurements.
Increase the scheduling concurrency only after measuring the maximum leaf
RSS.  No production cloud build is part of this contribution.

## Remaining costs

The shared residual source and support certificates must be checked once.
At nonpivot coordinates, every nonzero embedding entry still multiplies a
normalized residual, and the Boolean check still aggregates exact rational
coefficients.  Importing literal data and proof constants also has a fixed
cost; per-leaf RSS and dependency-loading time must be measured before
selecting a concurrency limit.  The source-only structural extension and
its shared helper remain compilation obligations.

The downstream modules `ResidualSound`, `ForwardLift`, `MarkedChart`, and
`Differential` continue to consume the same public theorem.  Their arbitrary
commutative-ring reasoning, including its applicability to nonreduced
rings, is untouched.
