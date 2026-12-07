# SYMMETRY_CLASSIFICATION detached integration candidate

Base: ef87f28ed67c57fe95963bf2e674ba0c54dfc39f.
Shared branch and PR #233 must remain unchanged until BOSS explicitly integrates.
All additions use SymmetryClassification-owned paths. No workflow, lakefile, release, existing certificate or cache changes.
No new kernel run was available or requested for this checkpoint; every Lean declaration below is a source candidate.

## Traceability and scope

| Assigned obligation | Source candidate or exact replay | Remaining |
|---|---|---|
| 3, 4, 26 | BinaryScheme.Symmetry and BinaryScheme.ConnectedSymmetry; SymmetryClassification/SchemeTransport; SymmetryClassification/CatalogueTransport: rawEquivalent_marked, catalogue_marked, accurate_marked | Kernel acceptance; connected ambient ideal lift if separately required by the original item |
| 4, 43 rational original data | SymmetryClassification/OriginalCertificate: G_binding, perm_binding, scale_binding, original_factor_equalities, original_marked_local_equivalence; six original SMS SHA-256s and 4,608 literal coefficients replayed | Kernel acceptance and independent replay of staged Python reproduction script |
| 10 | SymmetryClassification/TraceInvariant, TraceCertificate, Trace/*, Classification: four_class_classification, class_sizes | Kernel acceptance; direct binding of other three stored inputs to published family/chart at stated parameters |
| 14, rational 15, 16 | SymmetryClassification/ScalarKernel: gaugeVec_mem_ker, gaugeVec_independent, orbit_rank_le_141, dps48_orbit_rank, dps48_orbit_kernel_dimension | Kernel acceptance; actual derivative/rank transport or independent packed rank witnesses for all other marks |
| 15 | Independent exact replay of J=2153 and O=141 in F3 for all 21; existing ActualJacobianRank.dps48_jacobian_rank_rat establishes exact rational source theorem for DPS48 | The rational Jacobian upper bound for the three singleton classes is not inferred from F3; generate exact rational kernel witnesses if this goes beyond the manuscript |
| 43 and Kauers extension | paper.tex lines 127–145, inputs.json, Tomar Appendix B.1 | Full original catalogue authentication, exact per-file certificates and reduction/lifting transport; do not infer equivalence from invariant hashes |

## Manuscript mapping

- Lines 58–60: connected and discrete actions and 3 scalar directions.
- Lines 148–155: original accurate variant. The literal JSON constants are bound to the existing catalogue certificate, which uses raw integral layers before normalization.
- Lines 312–337: class sizes 18/1/1/1 and trace maxima 2/4/8/17; all 21 F3 rank checks.
- First-chart membership and the h ↦ -2-h involution require the actual family/transport statements; the classification module does not assert these.
- The four representative trace bounds were independently regenerated from the pinned stored input bytes. The kernel candidate checks the packed loops against raw factors and verifies the pair bounds separately, with an attaining pair. Signed 32-bit packing is used because the replacement contains a loop entry of magnitude 74752.

## Kauers provenance gate

Tomar certificate archive: DOI 10.5281/zenodo.23652770, exact filename mm444-f2-local-optimality-code-v2.0.zip, pinned SHA-256 in verification/inputs.json:
6a7673fd10dff805ec5ffd9a42a468cfd09386753d02649f08707ac5e2454572.
This archive is the source of repo/schemes/km47.txt, c3_47.txt, c4_47.txt, c5_47.txt in the pinned input manifest. It has not been fully retrieved/authenticated in this checkpoint.
The manuscript cites the public Kauers directories x47 (99,101 files) and 47 (19 files). Their exact archive manifests, individual filenames and digests are still required, as are explicit gauge witnesses or exact deduplication plus representative witnesses covering every file. These data are not silently replaced with the four or 19 representatives.

## Handoff

Use the detached commit tip given in PR #233's coordination comment; inspect the diff and integrate only with BOSS authorization. If the shared branch has advanced, cherry-pick/rebase locally first and check for conflicts. Do not force-push or launch a paid build.
For later targeted Lean verification, use the two standalone axiom audit modules SymmetryClassificationTransportAudit.lean and SymmetryClassificationClassificationAudit.lean, building their newly introduced local dependencies in the correct order. Register the candidate cones only when BOSS integrates. The existing branch CI does not automatically verify an unattached commit.
