# Verification scope

The ordered rational DPS48 point has 2304 factor coordinates and 4096 Brent equations.
The public tangent certificate gives rank 2153, hence embedding dimension 151.
The all-orders construction in the manuscript is distinct from the finite jet and
restricted-surface results. The public theorem establishing equality is conditional
on the two explicit family-and-arc hypotheses.

## Mathematical organization

- [Graph and marked coordinates](README.md)
- [Relative spectral residual closure](residual-closure.md)
- [Anchor and normal calculations](anchor.md)
- [Generic-to-marked transfer](marked-transfer.md)

## Independent exact replay record

The following checks were rerun on the recovered coefficient inputs using exact
arithmetic. These are individual verification results, not an end-to-end proof
certificate. All nonzero modular minors are used only to prove nonvanishing over
characteristic zero where the denominators are units.

| Calculation | Result |
|---|---|
| Full-field original target binding | 256 entry identities |
| Graph-shift binding | 32 nonstructural entries and 224 structural zeros |
| Marked graph matrix | eight full-field identities; determinant 1 |
| Marked coordinate transformation | denominator -128, Jacobian determinant 1/8 |
| Graph fiber | squarefree quartic witness and derivative 3995/10563 |
| Reflected-frame identities | exact even inverse and odd determinant relation |
| Nine reference anchors | exact commuting and graph checks |
| Residual matrix | nonzero 84-square minors 1785, 5839, 45409, 13532 modulo 3943, 18307, 65521, 65519 |
| Generic target matrices | five exact rank-three checks and three graph-shift determinant identities |
| Donor source scaling | 16 exact row and column factor bindings, 360 exact factor divisions |
| Moving frame and normal | 256 frame entries, 512 total derivative entries, rank-four normal quotient |
| Nonlinear receiving compatibility | four zero odd-diagonal identities; perturbed control has 66 nonzero terms |
| Coefficient operators | rank 448; minors 462 and 436 mod 1013 and 1019, 456 and 742 mod 1021 |
| Marked recovery | independent raw pivot reconstruction and all 1024 aggregate entries |
| Ordered tangent data | 614400 derivative equations, minor -2^83 |
| Integrated marked internal velocities | determinant 1/4 |
| Canonical plane descent | eight rational-function identities |

The separately prepared verification supplement, named
`DPS48_exact_verification_supplement.zip`, has SHA-256

`ed7eb46709eb15af93da8bfa8a0c2a771ea8d5d83088e9bc50b9dc8cfbf4fbde`.

It is not part of the current checkout. Its offline replay regenerates the
coefficient comparisons, nine reference checks, residual ranks, nonlinear
coefficient identities, marked divisor check and plane descent. Optional donor
determinant tests regenerate the sparse exact polynomial projections and packed
integer checks. They must be executed before claiming a fresh complete replay
of all three donor determinants.

## Reproduce what is present in this checkout

```sh
python3 -m pip install numpy sympy
python3 certificates/dps48/verify_graph.py
bash reproduce.sh
latexmk -pdf -halt-on-error paper.tex
```

Do not disable assertions. The public offline replay checks the original
certificates and does not establish all the all-orders hypotheses. The local
graph verifier checks characteristic-zero rational identities directly.

## Additional composition audit

See [composition of the all-orders argument](composition.md) for the boundary identities, precise geometric implication, further exact verification record, and the hashes of the four recovered supplements. The full composition is still being checked; the unconditional manuscript claims are unchanged.

## Remaining certificate obligations

The full coefficient-construction provenance, complete reflected receiving
family and its ordered ambient transport, the proof of the relative
pullbacks in the actual pivot ring, and a clean full donor replay must be
included and independently checked before releasing an unconditional
dimension-151 claim. One ambient transport replay did not finish within the
execution limit and is not recorded as a pass. No failed identity or
counterexample to dimension 151 is asserted.

The finite certificates in this checkout establish the unconditional bounds
143 and 151; the proposed all-orders argument and its verified intermediate
identities are documented separately. The binary local dimension and
mixed-characteristic results retain their original scope.
