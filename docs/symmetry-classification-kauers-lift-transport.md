# SYMMETRY_CLASSIFICATION — catalogue transport, detached continuation

Status: source candidate only. No Lean executable or Lake is available in the current environment; no kernel receipt is claimed.

## Mathematical advance

For an actual explicit binary symmetry word (BINARY_ORBIT's ActualEquivalence), lift each vertex matrix and scalar over any commutative coefficient ring R equipped with a field-valued residue map rho such that every element of nonzero residue is a unit. This includes the localization of the integers at 2 and arbitrary local coefficient rings with residue characteristic two. Each lift uses integer representatives and the determinant criterion; no false assertion that an odd determinant is a unit in Z is made. Connected actions and all three discrete generators then give a residue-compatible automorphism of the actual Brent coordinate quotient, including its nonreduced structure. Localization gives the corresponding marked-local-ring equivalence. Composing the inverse automorphism with evaluation at a hypothetical exact lift transports it to a certified representative. The existing all-order obstruction forces 2=0 in the target ring, excluding arbitrary characteristic-zero local lifts, including ramified DVRs and residue field extensions.

Declarations: LiftTransport.lean, actualEquivalence_mark_comp, actualEquivalence_marked_local, matched_lift_two_eq_zero and matched_no_lift. Audit entry: lean/SymmetryClassificationCatalogueLiftAudit.lean. This file is independent of the earlier detached rank chain and is based on a shared head containing BINARY_ORBIT's ActualEquivalence. It does not enumerate or assert the existence of a symmetry word for any unprovided catalogue table.

## Catalogue input gate

Tomar v2, Appendix B.1, https://hexagonmath.org/2611.00375v2, reports the following counts (external, not independently reproduced): x47, 99101 files (four distinct unordered tables, two AT47 and two KM47); 47, 19 files (13 KM47, five AT47, one C3). These are binary rank-47 collections, not the 21 rational rank-48 presentations.

Original directory endpoints:
- https://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/x47/
- https://www.algebra.uni-linz.ac.at/people/mkauers/matrix-mult/solutions/444/47/

Both endpoints failed web retrieval; a direct HTTPS attempt failed DNS resolution. The Tomar DOI record also failed web retrieval. Required original input: the complete dated directory listings, every original file's bytes, original filenames and SHA-256 digests, plus exact term-order deduplication and explicit symmetry witnesses for every distinct table. The individual filenames and digests cannot be truthfully supplied without obtaining the listings and bytes. The Tomar archive is pinned in verification/inputs.json: DOI 10.5281/zenodo.23652770, mm444-f2-local-optimality-code-v2.0.zip, SHA-256 6a7673fd10dff805ec5ffd9a42a468cfd09386753d02649f08707ac5e2454572. The archive's existence and hash pin do not establish that it includes the original directory snapshots. Verify its member manifest before treating it as a catalogue source.

Do not close audit items 3 or 43 (external scope) before the exhaustive data gate and Lean receipt. No shared-ref update, new branch, workflow dispatch, release or infrastructure changes.

## Integral local-ring continuation

IntegralTransport.lean applies the transported obstruction to the universal integral point at any actually matched table. Its local reduction map uses the global exact kernel (2) and explicitly clears a further denominator if a reduced numerator vanishes only after localization. Thus the proposed declarations identify the actual Z-local ring with the actual binary local ring and then with the matched representative's integral local ring; they give dimension 139, regularity, and 2=0. The binary local equivalence and regularity also apply after arbitrary field extension. This is an all-order transport, not a numerical rank check. The updated standalone audit prints the axiom dependencies of these declarations. Formal smoothness and orbit-openness transport in the external catalogue scope should be separately audited if the manuscript demands those Lean statements, and the full external catalogue gate remains open. All new source declarations remain uncompiled.
