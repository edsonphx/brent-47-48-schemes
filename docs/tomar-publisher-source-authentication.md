# Tomar publisher source authentication (items 43 and 53)

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/verify_tomar_source.py` → [`docs/publication-reproduction/source/verification/verify_tomar_source.py.txt`](publication-reproduction/source/verification/verify_tomar_source.py.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).

Reviewed revision: 5dc53bae640645b743c8ef3a7a2c552a33b79403.

The original Zenodo archive for DOI 10.5281/zenodo.23652770 supplied by the owner matches the SHA-256 pin in verification/inputs.json. It contains 784 unique members. Every one of the 783 records of repo/SHA256SUMS was authenticated and the manifest covers every member other than itself. The three inner checker-manifest entries were separately verified (they are already covered by the outer manifest).

All five rank-47 source tables in repo/schemes were independently decoded. The author uses cyclic tensor order (E_ij, E_jk, E_ki); the third factor is transposed for the ordered Lean input/output convention. All 11,280 literal coefficients match the five actual pinned Lean tables in the original term order, including the redundant independent AT47 source. No term permutation was needed.

Fresh exact bit-vector Gaussian elimination on the archive-derived factors gives Jacobian rank 2117 and symmetry differential rank 139 for every representative. The derivative has 142 generator columns (94 local scalings and 48 matrix-action directions), hence a three-dimensional kernel. Each 4,096-coordinate tensor equals matrix multiplication over F2, each mode's 47 factors are distinct, and each one-bit negative control is rejected. The sum-of-factor-ranks invariants are 278, 276, 272, 282 and 274, respectively, and are pairwise distinct.

Reproduce the archive and arithmetic checks with:

    python3 verification/verify_tomar_source.py /path/to/mm444-f2-local-optimality-code-v2.0.zip

Optionally pass a checkout root as the second argument for literal pinned Lean comparisons. The archive-only CLI was executed and the separate direct comparison used actual Git blobs; the optional checkout CLI was not separately executed. The exact executed script blob is recorded in verification/tomar_publisher_source_receipt.json.

The identified Tomar publisher authentication gap is discharged. Together with the AT47, KM47, Gamma47-B, rational scan, LWH, Moran-Schwartz-Yuan and Agarwal provenance receipts, the identified source tables are bound to the publication. This does not authenticate the exhaustive original Kauers HTTP catalogue or establish that every historic intermediate witness has been inventoried. It is not a replay of Tomar's archived optimality certificates, a Lean kernel receipt, or a global pass of items 43 and 53. No existing Lean file, cache, or scheduler configuration was modified.
