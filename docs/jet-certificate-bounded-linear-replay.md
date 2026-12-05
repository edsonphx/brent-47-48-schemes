# JET_CERTIFICATE: bounded exact linear replay

All 23,040 original archived signed coefficients are retained in exact 64-entry blocks. The indexed accessor is used directly in the existing integer tensor residual and modular dual pairing. The compatibility arrays are generated from the same indexed representation; `linearRows_getD` and `linearResidual_eq_dense` state the semantic connection to the original dense access and exact residual. No coefficient, field, target, rank conclusion or tensor identity is removed.

Ten row-level certificate modules preserve all 40 original residual blocks while dividing each 1,024-equation decision into four 256-equation decisions. They also retain the dual-orbit and dual-transverse checks for each row. Original public rank and residual conclusions remain in LinearBinding. No Lean compilation, CI or cloud execution was requested. Kernel acceptance and actual wall-clock/RSS measurements are outstanding.

## Higher-order sparse replay

The higher-order evaluator now exposes `NodePlan`, `factorRowWithPlan`,
`nodeFactorRows`, `packedFactorRows`, and `nodePackedTensors`. The
`residual_zero_of_cached_nodes` entry point transfers the exact cached
integer checks back to the original polynomial residual. The plan
validity premise checks every included weight and every excluded zero;
the original signed radix digit bound remains mandatory. No modular
substitution, sampling shortcut, axiom, or assumed certificate validity
is introduced.

There are 5005 simplex nodes. Counting the nonzero monomial evaluations
over all nodes gives the following exact support counts (including the
archive's different ordering for degree two, which does not change the
counts):

| Degree | Dense node/monomial pairs | Nonzero pairs |
| ---: | ---: | ---: |
| 0 | 5005 | 5005 |
| 1 | 50050 | 20020 |
| 2 | 275275 | 52195 |
| 3 | 1101100 | 110770 |
| 4 | 3578575 | 207295 |
| 5 | 10020010 | 355840 |
| 6 | 25050025 | 573205 |
| Total | 40080040 | 1324330 |

Thus a reused sparse plan can avoid decoding zero-weight coefficients
for approximately 96.70% of the original node/monomial pairs. This is
an operation-count reduction, not a measured speedup. Weight enumeration
and exact plan validation still cost work. The degree-six contraction
also uses only 28 of the 343 possible degree triples.

For the future archive consumer, materialize one bounded node batch at
a time, reuse the node-local evaluated factor rows and packed factors,
and check the bound and all required packed equalities against those
same rows. The cached entry point does not itself supply these archive
certificates. In particular, do not unfold the dense specification in
the concrete arithmetic replay, and do not materialize all 5005 nodes
at once. Actual Lean kernel sharing, elaboration time, memory use,
archive integration, and exact-head kernel acceptance remain unmeasured
or pending. The active archive data blocks and base-branch modules were
not changed. No Lean build or CI run was requested.
