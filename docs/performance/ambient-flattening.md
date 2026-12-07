# Ambient flattening: exact residual sharing and structural pivots

## Delivery status

This is a code candidate against `lean/to-compile`, based on
`16dfb3f5002ebc99999f2c979d528057ee4a6b88`. The failed release used
`ddaed52eeda38027fc584221d9efa3e90cd09633`.

The user subsequently instructed **“no build just code.”** Compilation and
benchmark work stopped. The final structural pivot integration is source
reviewed and **has not been compiled**. The PR must remain a draft, with
automatic CI skipped. No production cloud build was requested, and no merge
is authorized by this delivery. The existing workflows and acceptance gates
are unchanged; skipped checks are not successful checks.

Earlier local results are recorded below with their exact scope. They do not
establish that the final branch, the complete residual binding, or any complete
flattening theorem has been kernel verified.

## What changes

The original `residual`, `flatten0`, `flatten1`, `flatten2`, `flattenCheck`,
`eqCheck`, embeddings, exterior factors, and downstream mathematical objects
are unchanged. The three public theorem declarations remain:

```lean
theorem flatten0_checks (i j k : Fin 16) : flattenCheck 0 i j k=true
theorem flatten1_checks (i j k : Fin 16) : flattenCheck 1 i j k=true
theorem flatten2_checks (i j k : Fin 16) : flattenCheck 2 i j k=true
```

### Shared exact residual certificates

`Ambient/Certificates/ResidualData` contains literal sparse polynomials for
all 4,096 coordinates. `Certificates.Residual` binds every literal to the
original definition with the theorem

```lean
Certificates.residual_eq (i j k : Fin 16) :
  residual i j k = Certificates.residualPoly i j k
```

This is equality of sparse lists, including exponent functions and rational
coefficients. It is stronger than equality of polynomial denotations and is
the bridge needed to preserve the original Boolean result.

The binding is compositional. There are 1,536 exact exterior-factor witnesses,
384 embedding-entry witnesses, three embedding-denominator witnesses, one
common-denominator witness, and 4,096 residual witnesses. Residual bindings
use the already bound exterior literals. Flattening checks use the already
bound residual literals. The original 110,592 residual-expression occurrences
therefore refer to 4,096 shared certificates, rather than independently
reconstructing their source formulas. This is a structural work reduction,
not a claimed measured speedup.

The Python producer reads the scalar formula tables from the original Lean
source and proposes exact rational literals. Its output is untrusted. Every
literal that contributes to an original theorem has a Lean equality
obligation. A generator error cannot establish the final theorem without
passing those kernel checks.

### Exact specialized arithmetic

`Certificates.Arithmetic` reuses `SparseExpression`'s cached-key sort and its
exact stable-order equality theorem. Its operations satisfy:

```lean
normalEq p = SparsePullback.normal p
mulEq a b = a * b
subEq a b = a - b
eqCheckEq a b = eqCheck a b
```

`mulEq` returns immediately for an empty left factor and then for an empty
right factor. Each flattening sum places the embedding coefficient first,
so zero entries avoid inspecting the associated residual. Literal exponent
vectors also reset the deeply nested function expressions that source
arithmetic otherwise constructs. The final general checker retains both
normalizations present in the original Boolean definition; it does not assume
unproved idempotence.

No globally shared arithmetic module is modified. In particular, the source
of `SparseRat`, `SparsePullback`, `StructuralMergeSort`, `SparseExpression`,
and `KernelReflexivity` is preserved.

### Structural Boolean proof for all 6,144 pivot coordinates

The packed base-64 monomial key is not injective on arbitrary exponent
vectors. Consequently, unrestricted polynomial-denotation equality cannot
be used as a converse to `eq_of_check`.

The additive `Certificates.Canonical` layer supplies the missing hypothesis:
`CollisionFree p` means that equal keys among terms of `p` imply equal
exponent vectors. The proof establishes the following facts about the
original checker:

1. Sorting preserves support and orders keys.
2. Under collision freedom, collapsing gives strictly increasing keys with
   nonzero coefficients.
3. A polynomial with such a list representation and zero denotation has an
   empty list, by its monomial coefficients.
4. Normalization preserves collision freedom. Multiplication by a single
   monomial translates all keys by the same number and also preserves it.
5. Therefore `eqCheck p (normal p) = true` under the explicit support premise.

`Certificates.ResidualCanonical` proves collision freedom once for each
literal residual, using a linear adjacent-key ordering check. The
`Certificates.Pivot.pivot_eqCheck` lemma then handles a delta embedding row
and a monomial denominator without evaluating residual multiplication or
normalization. Each mode binds its eight pivot rows to that pattern by 64
small exact embedding-entry checks.

All 2,048 pivot coordinates in each mode use this generic Boolean proof.
The generated pivot leaves contain theorem applications, with no retained
expensive fallback computation. The other 2,048 coordinates per mode retain
individual closed checks on literal polynomials. In mode 2, 512 of those are
the zero embedding rows `k = 6` and `k = 13`, whose residual witnesses are
empty lists.

The final extension and its integration were written after the no-build
instruction and are explicitly uncompiled. There are no placeholder proofs,
additional axioms, or changes to the mathematical statements.

## Dependency and cache design

The original `Residual` has 91 repository modules in its transitive import
graph because it also defines the projected check, which depends on the
transport archive parser. Literal data and the closed mode checkers are
separate from source binding, so arithmetic leaves do not import that chain.
Only final theorem assembly imports the exact source-binding interface.

Residual data, binding, and support certificates are organized into 16-coordinate
rows and 256-coordinate planes. Each mode has 256 independently compiled
16-coordinate leaves and 16 row aggregators. Every nonpivot identity has its
own closed kernel check; aggregators only combine proof constants. The mode
coordinate determines the shard: `i` for mode 0, `j` for mode 1, and `k` for
mode 2.

Pinned Lean `4.29.1`, Mathlib commit
`5e932f97dd25535344f80f9dd8da3aab83df0fe6`, the lockfile, global arithmetic
sources, source archive, and production trust gates are unchanged. Existing
upstream compilation artifacts can remain valid. The changed flattening
theorems and their downstream dependents naturally need recompilation.

The local diagnostic runner writes to `.lake/ambient-bench`, separate from
Lake's production cache. It does not fabricate Lake traces or mark a release
verified. It builds only explicitly named targets and, when requested,
their local dependencies, one process at a time with resource limits.

## Evidence collected before the no-build instruction

### Exact rational computation

The independent witness producer obtained 4,096 residuals with 129,652 total
terms, including 1,533 zero residuals. The maximum was 287 monomials, matching
the incident report. The largest exterior factor was `outer 7 2 15`, with
90 monomials. A residual product had at most 216 raw monomials, and a residual
sum had at most 514 terms before normalization.

Each mode agent replayed every one of its 4,096 identities using exact
`Fraction` arithmetic, without sampling. These are diagnostic checks of
candidate data, not Lean proofs or substitutes for source binding.

| Mode | Exact witness identities | Largest raw single product | Largest concatenated RHS | Example dense coordinate |
|---|---:|---:|---:|---|
| 0 | 4,096 passed | 1,386 | 2,425 | `(5,14,15)` for RHS length |
| 1 | 4,096 passed | 1,162 | 2,169 | `(4,14,15)` |
| 2 | 4,096 passed | 736 | 1,141 | `(5,14,1)` for RHS length |

Full replay receipts, timing methodology, and source-only qualifications are
in the three mode reports. Their runs used roughly 2–4 seconds and 68–73 MiB
RSS each. This does not predict kernel runtime.

### Targeted kernel compilation

These modules completed locally with the pinned toolchain before the stop:

| Scope | Wall time | User + system CPU | Peak RSS |
|---|---:|---:|---:|
| New exact arithmetic interface | 1.768 s | 1.716 s | 2,388,940 KiB |
| All 384 embedding and 3 denominator list bindings (`Certificates.Data`) | 12.754 s | 12.681 s | 2,610,900 KiB |
| Largest selected literal-data row (`ResidualData.Row04_14`) | 43.649 s | 43.024 s | 2,538,180 KiB |

Original arithmetic dependencies and the original embedding modules also
compiled. An earlier prototype of the canonical checker-completeness core
compiled; the subsequently split and extended final files did not. No
flattening leaf, complete residual binding, public flattening theorem, or
downstream integration is claimed kernel verified.

The selected data-row result measures declaration elaboration, not an identity
proof. Its cost is a remaining bottleneck. The local pinned imports alone
occupied about 2.3 GiB RSS. A 2 GiB address-space limit failed during imports,
and 4 GiB failed thread creation; 6 GiB address space, one worker, 45 seconds
CPU and 60 seconds wall supported the completed probes. No production build
or unconstrained workload was run.

## Commands for later verification — not executed after the stop

From the repository root, source generation is:

```sh
python3 lean/ci/ambient_certificate_data.py
python3 lean/ci/generate_ambient_flatten0.py
python3 lean/ci/generate_ambient_flatten1.py
python3 lean/ci/ambient_flatten2.py
```

The generators also have read-only `--check` modes. When compilation is
authorized again, first obtain the pinned dependencies and use small explicit
targets. For example, from `lean/`:

```sh
python3 ci/ambient_compile.py \
  Brent.Paper2.Archive.Ambient.Certificates.Arithmetic \
  --dependencies --memory-mib 6144 --cpu-seconds 45 --wall-seconds 60 \
  --report /tmp/ambient-arithmetic.json
```

The exact underlying compiler invocation is:

```sh
lean -j1 -DElab.async=false -s 65536 -o OUTPUT.olean SOURCE.lean
```

For individual coordinates, after their imports have been compiled:

```sh
python3 lean/ci/ambient_flatten2_bench.py --mode 0 --probe 5,14,15 \
  --memory-mib 6144 --cpu-seconds 45 --seconds 60
python3 lean/ci/ambient_flatten2_bench.py --mode 1 --probe 4,14,15 \
  --memory-mib 6144 --cpu-seconds 45 --seconds 60
python3 lean/ci/ambient_flatten2_bench.py --mode 2 --probe 5,14,1 \
  --memory-mib 6144 --cpu-seconds 45 --seconds 60
```

`--probe` measures the literal Boolean program. `--leaf` compiles the actual
leaf source, including its structural pivot proof when applicable. The runner
does not build missing imports. Use `--olean-dir lean/.lake/ambient-bench` for
the isolated diagnostic artifacts. Only move from one identity to a
16-coordinate leaf after a safe measurement; no parallelism beyond one process
is recommended until nonpivot and source-binding peaks have been measured.

## Remaining verification and engineering work

- Elaborate the final canonical extensions, generic pivot lemma, three pivot
  wrappers, and shared adjacent-key certificate assembly.
- Compile every exact exterior and residual binding. Candidate literals and
  their replay do not discharge these obligations.
- Measure individual original-versus-cached identities under identical limits,
  then selected 16-coordinate leaves. No such Lean speedup measurement exists
  for this final branch.
- Compile all three public theorems, run their transitive axiom audits, and
  compile `ResidualSound`, `ForwardLift`, `MarkedChart`, and `Differential`.
- Profile literal declaration elaboration and memory before choosing production
  concurrency. The current shard size is conservative and provisional.

## Projected-team interface

The separate Projected work exposes `ProjectedCertificates.basisResidual_eq`
with orientation `basisResidual a b c = residual (pivots 0 a) (pivots 1 b)
(pivots 2 c)`. The shared interface here composes directly:

```lean
(ProjectedCertificates.basisResidual_eq a b c).trans
  (Certificates.residual_eq (pivots 0 a) (pivots 1 b) (pivots 2 c))
```

This supplies its required exact residual premise without recomputing the 512
projected residuals. No dependency on the separate Projected branch is added
here, and no Projected source is changed. The integration handoff should use
this equality rather than a semantic-only equality or a second set of residual
certificates. The existing arbitrary-commutative-ring, including nonreduced-ring,
interpretation remains in the unchanged downstream soundness chain.
