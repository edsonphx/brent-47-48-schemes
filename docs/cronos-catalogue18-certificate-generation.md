# Catalogue18 integer-certificate rollout and preflight

The previous sparse rational pilot is superseded by the eleven-entry CRONOS
integer generator in commit `3e361958bca9440a62a4399e1607ea5d418d709b`. The historical pilot is preserved in
PR #218. ATLAS and BOREAS contributions remain in the integrated history.

## Shared helper integration

CRONOS rollout `52bfa78466ac47ebd648eaf885b751425ff4b9ef` is integrated using its shared
ATLAS integer transport, already compiled in cloud run 47356852722.
All eleven original witnesses, gauge theorem types and theorem tails are
preserved; the prior bounded identity/inverse permutation proofs remain
unchanged. The generator regenerates 46 source files byte-identically
from this integrated overlay. See [the rollout manifest](cronos-catalogue18-rollout-manifest.json).
The prior manifest records the earlier independent denominator implementation.
The unused CronosInteger helper is retained for compatibility; no new
certificate depends on it.

## Verification structure

- CRONOS: five independent integer-certificate families and six exact
  witness variants, 240 summand certificates in 30 eight-summand modules.
  The full 25,344 original scalar gauge equations passed exact BigInt
  replay. See [the original generation manifest](cronos-catalogue18-integer-manifest.json).
- ATLAS: two independent families in twelve eight-summand modules;
  the two T204 variants reuse the T204 theorem.
- BOREAS: the existing three sets of 48 integer summand proofs have now
  been split into eighteen eight-summand modules. The data and arithmetic
  proofs are unchanged; only the required cross-module names are exposed.
- All thirteen remaining direct permutation-injectivity decisions are
  replaced with a proof using an identity or an explicit inverse on 48
  indices. All 624 identity/inverse checks were replayed independently.

Original public gauge, raw and equivalence propositions remain mandatory.
The generator and exact arithmetic replay are diagnostics, not kernel
receipts. The Lean kernel, unchanged full target inventory policy, and
global axiom audit are still required. No measured peak-memory result is
available for the completed rollout.

## Reproduction (repository root)

```sh
node lean/ci/generate_catalogue18_integer.mjs --all --out /tmp/cronos-int-all
node lean/ci/generate_catalogue18_integer.mjs --all --out /tmp/cronos-int-all --check
python3 -m unittest lean/ci/test_catalogue18_integer_plan.py -v
python3 -m unittest lean/ci/test_catalogue18_cronos.py -v
python3 lean/ci/generate_catalogue18_cronos.py --check
```

The generator writes only to an external staging directory. The legacy
Python command delegates sparse block generation to the integer generator.
The source-level preflight does not substitute for compilation, and the
complete Python/Node CLI regression suites still need execution in a
normal checkout.
