# ATLAS — Binary and symmetry formalization audit
Base: 62065d53d123d6bea1d389a2ffc6d66b82860d57. New Lean files are **source-level candidates, NOT kernel verified**.
No local Lean/Lake toolchain was available; no paid compilation was requested. No production imports,
release branches, CI or cache settings are changed. Review and compile these modules independently
before adding them to the production import graph. The original numbered 45-item audit document
was not located in the inspected tree; item mappings below follow the owner's assignment, not an
assertion that the exact original numbering has been independently recovered.

| Assigned audit item(s) | Exact declarations / evidence | Dependencies | Status |
|---|---|---|---|
| 1, 2 (binary dimension and regularity) | Brent.Paper2.Atlas.binary_regular, binaryOver_jacobian_rank, binaryOver_orbit_rank, binaryOver_dimension, binaryOver_regular | Orbit.orbit_rank, Orbit.binary_localDimension_ge_139, binary_jacobian_rank, pointLocalRing_regular, Census.Minors | Source candidates; extension to any field map from F2; smoothness as a scheme morphism and local openness still open |
| 17, 18, 19 (integral/ramified argument) | binary_cokernel_functional, obstruction_iff_functional; existing no_prescribed_mod4_lift | BinaryLift.residual_not_in_image; dual separation | Cokernel equivalence candidate; actual integral cotangent rank, special-fiber local-ring identification, regularity, 2=0, and arbitrary DVR consequence remain open. No extrapolation from mod 4 alone. |
| 44, binary 45 | binary_cokernel_functional; gamma_equivalent_c5; verification/atlas_binary_binding.py | original NPZ, Hensel supports, Gamma certificate | Exact external replay; Lean functional equivalence and Gamma factor check candidates; rank-multiset invariant and pairwise inequivalence over algebraic closure still require kernel proof |
| 3, 4 | Brent.Atlas.rotation, reversal, termPermutation, EquationSymmetry.ideal_map, coordinateEquiv, evaluation_comp, markedLocalEquiv, pointLocalEquiv, schemeIso | actual equation, brentIdeal, MvPolynomial.renameEquiv, quotientEquiv, Localization.AtPrime, Spec | Source candidates for discrete symmetries over any coefficient ring; connected action and integral basis-change lifting still open |
| 13, 14, 15, 16 (assigned portions) | existing Orbit.coefficient_differential, Orbit.DPS48.independent, Early.Catalogue18.equivalent_accurate | Orbit/Deformations, Catalogue18 | Exact scalar-kernel dimension and upper rank bound not yet formalized here; accurate-presentation local-ring/regularity/rank transfer and exhaustive Kauers extension remain open |
| 43 (binary) | verification/atlas_binary_binding.py; original table blob IDs below | exact NPZ input, factorIndex, actual tables and JSON witnesses | Independent in-session exact replay passed all 13,536 entries, six tensor identities, six rank pairs, six Appendix witnesses, rank fingerprints, and all 2,256 Gamma factor comparisons; Python reproduction script added but not itself executed in this environment |

## Exact independent replay receipt (not a Lean kernel receipt)

Input Git blob: b00224274744026baf7c77c0269a24f91e623108. Every array is little-endian int64, shape (47,3,16), C order.
The six table blobs and witness weights are:

| Table | Lean Git blob | Rank J | Rank [J|F/2] | Witness weight |
|---|---|---:|---:|---:|
| AT47 | 04e9be7663d2a3ccddbb4c83e6ac0e8ec675ace2 | 2117 | 2118 | 520 |
| KM47 | 20055198a985a458a202bb617d70accef92b7cc3 | 2117 | 2118 | 290 |
| C3 | e2d8d37db394dc67832732a3f5e0e621a9dccdea | 2117 | 2118 | 606 |
| C4 | f7dc1ff711dec7030cf4f0f2c532273ef16b1400 | 2117 | 2118 | 620 |
| C5 | 121637a1eb4844985a694d4f3056ac1d56c8816e | 2117 | 2118 | 253 |
| Gamma47-B | bc1acf4ea9a80fe9823483cc7b4611d685d96e68 | 2117 | 2118 | 682 |

The distinguishing sorted-rank-triple multiplicities for (111,113,122):
AT47=(3,7,0), KM47=(2,8,2), C3=(2,6,5), C4=(1,9,0), C5=(1,9,6).
Gamma47-B=(1,9,6) and the entire fingerprint agrees with C5. Explicit Gamma comparison was
replayed in cyclic coordinates using the three invertible matrices and the 47-term bijection.

External provenance: verification/inputs.json pins the original upstream AlphaTensor NPZ,
Tomar Zenodo ZIP, and Zaru JSON URLs and SHA-256 digests. The checked binding is to the
repository's frozen NPZ, not a fresh download from those upstream sources. No claim of
independent upstream acquisition or of complete Kauers census validation is made.

## Shared interface for HELIOS/PROMETHEUS

The finite symmetry interface is EquationSymmetry over arbitrary commutative rings:
a variable permutation with a matching equation permutation, the exact ideal equality,
the coordinate quotient ring equivalence and the marked local equivalence.
The latter accepts residue maps to a field even when the coefficient ring differs.
The connected-action interface should extend this using fixed units and the existing
Decomposition.changeBasis/map_changeBasis and rescale/map_rescale, rather than duplicating
the data or modifying the production cache. No direct communication with the other agents
was available in this environment.

## Remaining mathematical closure

For the integral local ring A at the binary residue mark, construct the ambient maximal ideal
generated by the 2256 translated variables and 2. Modulo its square, expand the actual cubic
equations with the additional half-residual column, and identify the quotient cotangent
space by the existing augmented rank 2118. Show the reduction A/(2) identifies with the
binary local ring (dimension 139), then apply the dimension/embedding-dimension comparison.
Regularity gives a domain; quotient by a nonzero 2 strictly drops dimension, contradiction.
Only after proving 2=0 in A can the specialization map to an arbitrary mixed-characteristic
DVR (with any residue field extension) be excluded. No unramified-only proof may be substituted.

For the complete Kauers claim, obtain an authenticated file-level census for x47 and 47
(99,101 and 19 files in the manuscript), canonical term-order normalization of each file,
and explicit orbit certificates for every distinct normalized table. A finite set of
representative examples is not an exhaustive census.

## Reproduction (no cloud dispatch)

From the repository root:
    python3 verification/atlas_binary_binding.py
From lean/ using the existing pinned toolchain and dependencies:
    lake env lean Brent/Atlas/Symmetry.lean
    lake env lean Brent/Atlas/SchemeSymmetry.lean
    lake env lean Brent/Paper2/Atlas/BinaryGeometry.lean
    lake env lean Brent/Paper2/Atlas/GammaEquivalence.lean

These are explicit validation instructions, not evidence that any of these commands ran.
