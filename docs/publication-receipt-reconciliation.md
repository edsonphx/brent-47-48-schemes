# Publication receipt reconciliation

Reviewed revision: a5aff5d269351be2dc141d289d6a8899fcaf9148. This checkpoint concerns items 43, 47 and 53, with a limited historical namespace check for item 3.

## Executed checks

* All 39 top-level JSON receipts/authentication records in verification/ and replay/receipt records in docs/ were read from the actual Git tree. 188 occurrences of 40-hex Git blob pins match objects in that tree (repeated references count repeatedly, and this is not a count of mathematical certificates). The 17 non-present blob occurrences are classified separately from historical commit references: 12 references to eight old Kauers blobs; two to the earlier finite-jet preparer; three to original external repositories.
* The eight historical Kauers source files were directly fetched at their respective revisions and compared line-by-line with all four current files. Only lines 1 and/or 4 (the import and open namespace) differ. All coefficient and witness text is unchanged. This preserves the earlier exact replay of the recovered nineteen tables; it is not authentication of the full original catalogue.
* The earlier finite-jet preparer was already superseded by the independent exact seed reproduction (101,376 bytes, rank 141 and combined rank 151). The original higher-order execution remains tied to its historical script version.
* The exact committed Agarwal verifier was independently rerun on the owner-supplied publisher ZIP. Its Git blob and SHA-256 both match the pinned script. All 485 manifest entries, 4,608 table coordinates, 8,192 tensor equations and twelve regenerated terms passed again, including byte-identical replacement export.
* Item 47's remaining weighted-skew comparison is already covered by weighted_source_coefficient_receipt.json: 16 matrix entries and 228 grouped exact full-field coefficient obligations, zero mismatches. All eleven reviewed Lean blobs remain present byte-for-byte at this revision. This resolves the specific weighted-skew correspondence gap, not kernel acceptance.

## Current versus executed script revisions

The four optimized upstream scripts differ from the checkpoint in upstream-coefficient-regeneration.md. Direct source diffs show exact degree/norm memoization, reuse of denominator bounds and extra fail-closed input checks. Historical runs retain their original script identities; these optimized script versions have not all been replayed against the full original archive in this session. Do not silently promote the historical arithmetic results to a current-version execution.

## Remaining publication boundaries

The Tomar publisher ZIP pinned in verification/inputs.json still needs fresh authentication and literal comparison of its four source members. The 21 rational presentations now have publisher-level source recovery as recorded by the SMS, LWH, Moran-Schwartz-Yuan and Agarwal receipts. The receipt filename census is not an exhaustive manuscript-to-coefficient/witness inventory. The full manuscript certificate inventory, any remaining current-version replay, original Kauers census and frozen-head Lean/axiom gates remain separate. Items 43 and 53 are not declared unconditionally complete.

All old receipts are preserved byte-for-byte. No Lean build, CI dispatch, paid cloud job, cache change or existing Lean source change was performed.
