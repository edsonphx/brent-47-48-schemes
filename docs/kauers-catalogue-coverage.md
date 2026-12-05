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

## Double-check: exact source binding and indexed replay

The audit now imports only the production namespace and prints the
recovered directory's aggregate dependencies directly. This avoids an
unregistered top-level audit module import.

The checker independently decodes the three actual Lean representative
arrays (6,768 coefficients) and compares them against the transcription,
including third-factor transpose. Strict token parsing rejects whitespace
within a variable. Once a canonical table is discovered, the checker
indexes the exact 48-bit term codes and all their matching slots. Repeated
files now require no sort and retain exact multiset multiplicities and
one-to-one permutations. A 64 KiB output buffer reduces synchronous
writes. A class-specific search budget exhaustion permits an attempt
against the other class; failure to find an explicit witness still
prevents publication of a receipt.

The exact amended arithmetic functions passed a synthetic 99,101-file
test over four recovered distinct tables (4,657,747 exact term bindings),
including a wrong-multiplicity control. This is not an authenticated x47
scan or a wall-clock/RSS benchmark. No Lean build or CI dispatch.

## Complete downloaded snapshot (2026-12-05)

The received ZIP contains all 19 and all 99,101 expression files listed
by 273 captured directory listings, with no missing or extra expressions.
ZIP CRC verification succeeded. Exact term multiset census yields four
x47 tables, with 52,319 KM47, 1,768 AT47, 26,413 AT47 and 18,601 KM47
presentations, respectively. The 19 original 47/ file hashes match the
historically recorded SHA-256 values, and the canonical mask digests match
all recovered Lean tables. The concrete canonical certificates and
normalized finite inventory are in CatalogueSnapshot.lean. The original
47/ term orders are encoded as compositions of swaps. The separate
original-order payload for x47 uses the same swap decoder, and its
archive provenance is checked externally. The source hashes and exact
four witnesses are recorded in verification/kauers-catalogue-snapshot-receipt.json.
The received archive used disabled TLS certificate validation; directory
listing consistency is not independent server authentication. No Lean
kernel run or manual CI dispatch is claimed.

The second independent check also compared the 19 recovered Lean tables
literally with the original ordered expressions (893 term bindings).
The complete original-order payload was generated and decoded for every
one of the 99,101 files, and supplied separately as a proof bundle with
its SHA-256 recorded above. The bundle contains X47SnapshotData.lean,
X47Snapshot.lean, KauersOriginalSnapshotAudit.lean, a compressed per-file
receipt and inventory, and replay/registration scripts. These larger
artifacts are not yet part of this commit. Their publication and frozen
head Lean kernel acceptance remain separate gates.

## One-command publication of the complete original-order bundle

The exact 12,057,900-byte proof bundle has SHA-256
`24d11e20aef1034fb6ed44e670390f4995cb48245dd9715c235ac212ad16ca16`.
In a clean checkout of the existing PR branch, run:

```sh
python3 verification/install_kauers_snapshot.py /path/to/kauers-snapshot-proof-bundle.zip --push
```

The installer verifies the archive, binds all original-order data to the
actual checkout, registers the original-order audit, and makes a normal
non-forced push. It does not run Lean, invoke CI, or touch cache files.
Without --push it installs and verifies without committing. The installer
alone does not constitute publication of the large payload. The captured
inventory and class census agree with Tomar, Appendix B.1, version 2
(https://hexagonmath.org/2611.00375v2), but that corroboration is not an
independent checksum for the official upstream x47 bytes.
