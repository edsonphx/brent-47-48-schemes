# Kauers catalogue coverage

Item 3. The manuscript uses Tomar Appendix B.1 as an external census:
x47 has 99,101 files and four unordered tables, two AT47 and two KM47;
47 has 19 files (5 AT47, 13 KM47, 1 C3). This addition does not pretend
that the original snapshots have been independently authenticated.

## Mathematical interface

CatalogueCoverage.lean transfers each literal term permutation and
canonical symmetry certificate into the actual marked-local-ring
equivalences, dimension 139, regularity, characteristic two and no-lift
conclusion. The nineteen recovered tables instantiate the interface.
The x47 theorem requires actual coverage data and does not impose
an arbitrary ordering on the four canonical tables. It does not
separately formalize smoothness or scheme-level orbit-openness transport.
No Lean compilation or CI dispatch was performed.

## Exact offline checker

Run `node verification/kauers_catalogue_census.mjs --self-test`.
The arithmetic core was executed independently against the retrieved
source blobs, with 19 stored matches, 77,824 tensor identities, three
fresh exact gauge searches, negative controls and 10,000 synthetic
reorderings. See the scoped receipt. The complete checkout driver
was not run against a real full snapshot.

For an independently authenticated immutable snapshot with directories
47 and x47, supply a separately pinned JSON manifest
`{"47":{"relative/path":"sha256"},"x47":{...}}` and trusted digest:

```sh
node verification/kauers_catalogue_census.mjs SNAPSHOT MANIFEST.json TRUSTED_SHA256 NEW_RECEIPT.jsonl
```

Each path and SHA-256 is checked before accepting its literal table.
The exact 48-bit triple encoding fits in the integer-exact range of
JavaScript numbers and the fixed-width sorted encoding is injective,
including multiplicities. No hash collision assumption is used for
deduplication. The per-file term permutations are checked literally.
Rank colors prune the search but never certify equivalence; all successful
witnesses require two-sided inverses and the 141 matrix identities.
Both the permutation and the gauge enumeration have explicit fail-closed
budgets. Unrecognized expression syntax is rejected, not guessed.

The large directory is streamed one file at a time; only the manifest,
path inventory, four canonical tables, and current file are retained.
Receipts are streamed to a private temporary file, synchronized and
published without overwriting only after the complete census passes.
The final JSONL completion record must be present. A caller-created
manifest does not establish upstream provenance. Original files, a
trusted complete inventory, Lean instantiation of the 99,101 exact
bindings and frozen-head kernel/axiom checks remain necessary. This
is not a complete item 3 closure or a measured compilation speedup.
