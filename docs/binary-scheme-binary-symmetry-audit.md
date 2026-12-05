# BINARY_SCHEME — Binary and symmetry formalization audit

> **Archived reproducer.** The script named below was moved out of the active tree and kept as inert text: `verification/binary_scheme_binary_binding.py` → [`docs/publication-reproduction/source/verification/binary_scheme_binary_binding.py.txt`](publication-reproduction/source/verification/binary_scheme_binary_binding.py.txt). Commands in this document use the original paths; run them in a separate worktree at `9559236a6a28` (or the receipt's own pinned revision) as described in [publication-reproduction/README.md](publication-reproduction/README.md).
Base: 62065d53d123d6bea1d389a2ffc6d66b82860d57. New Lean files are **source-level candidates, NOT kernel verified**.
No local Lean/Lake toolchain was available; no paid compilation was requested. No production imports,
release branches, CI or cache settings are changed. Review and compile these modules independently
before adding them to the production import graph. The original numbered 45-item audit document
was not located in the inspected tree; item mappings below follow the owner's assignment, not an
assertion that the exact original numbering has been independently recovered.

| Assigned audit item(s) | Exact declarations / evidence | Dependencies | Status |
|---|---|---|---|
| 1, 2 (binary dimension and regularity) | Brent.Paper2.BinaryScheme.binary_regular, binaryOver_jacobian_rank, binaryOver_orbit_rank, binaryOver_dimension, binaryOver_regular | Orbit.orbit_rank, Orbit.binary_localDimension_ge_139, binary_jacobian_rank, pointLocalRing_regular, Census.Minors | Source candidates; extension to any field map from F2; smoothness as a scheme morphism and local openness still open |
| 17, 18, 19 (integral/ramified argument) | binary_cokernel_functional, obstruction_iff_functional; existing no_prescribed_mod4_lift | BinaryLift.residual_not_in_image; dual separation | Cokernel equivalence candidate; actual integral cotangent rank, special-fiber local-ring identification, regularity, 2=0, and arbitrary DVR consequence remain open. No extrapolation from mod 4 alone. |
| 44, binary 45 | binary_cokernel_functional; gamma_equivalent_c5; verification/binary_scheme_binary_binding.py | original NPZ, Hensel supports, Gamma certificate | Exact external replay; Lean functional equivalence and Gamma factor check candidates; rank-multiset invariant and pairwise inequivalence over algebraic closure still require kernel proof |
| 3, 4 | Brent.BinaryScheme.rotation, reversal, termPermutation, EquationSymmetry.ideal_map, coordinateEquiv, evaluation_comp, markedLocalEquiv, pointLocalEquiv, schemeIso | actual equation, brentIdeal, MvPolynomial.renameEquiv, quotientEquiv, Localization.AtPrime, Spec | Source candidates for discrete symmetries over any coefficient ring; connected action and integral basis-change lifting still open |
| 13, 14, 15, 16 (assigned portions) | existing Orbit.coefficient_differential, Orbit.DPS48.independent, Early.Catalogue18.equivalent_accurate | Orbit/Deformations, Catalogue18 | Exact scalar-kernel dimension and upper rank bound not yet formalized here; accurate-presentation local-ring/regularity/rank transfer and exhaustive Kauers extension remain open |
| 43 (binary) | verification/binary_scheme_binary_binding.py; original table blob IDs below | exact NPZ input, factorIndex, actual tables and JSON witnesses | Independent in-session exact replay passed all 13,536 entries, six tensor identities, six rank pairs, six Appendix witnesses, rank fingerprints, and all 2,256 Gamma factor comparisons; Python reproduction script added but not itself executed in this environment |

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

## Shared interface for RATIONAL_FAMILIES/PROMETHEUS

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
    python3 verification/binary_scheme_binary_binding.py
From lean/ using the existing pinned toolchain and dependencies:
    lake env lean Brent/BinaryScheme/Symmetry.lean
    lake env lean Brent/BinaryScheme/SchemeSymmetry.lean
    lake env lean Brent/Paper2/BinaryScheme/BinaryGeometry.lean
    lake env lean Brent/Paper2/BinaryScheme/GammaEquivalence.lean

These are explicit validation instructions, not evidence that any of these commands ran.

## Second BINARY_SCHEME checkpoint — integral obstruction and actual tangent equality

All additions below are source-level candidates. The local execution environment was
checked again: no Lean, Lake or Elan; git transport from the container has no DNS.
The GitHub connector is the repository transport. No proof below has a kernel receipt.

| Obligation | Declaration | Dependencies | Status |
|---|---|---|---|
| Integral universal point | Brent.BinaryScheme.universal, universal_solves, evaluate, universal_map_evaluate | CoordinateRing, actual brentIdeal generators | Candidate |
| Actual integral local ring and residue map | Brent.Paper2.BinaryScheme.integralMark, IntegralBinaryLocalRing, integralResidue, integralResidue_ker, universalIntegral_residue | universal point, Localization.AtPrime, original binary table | Candidate |
| Weighted integral relation | Brent.Paper2.BinaryScheme.integral_witness, two_mem_ideal_sq, two_mem_residue_sq | binary_cokernel_functional, residual_twice, exact entry_line, jacobianColumn_cast | Candidate; arbitrary residue extensions, no restriction on ramification |
| First cotangent obstruction in the actual ring | integral_two_mem_maximal_sq | actual residue map and weighted cubic expansion | Candidate; proves 2 in m², NOT 2=0 |
| Equality of binary tangent and orbit spaces | orbitDifferential_range, coefficient_mem_tangent, binaryOver_tangent_eq_orbit, binaryOver_tangent_lifts | coefficient_differential, rank 2117, orbit rank 139, base change of minors | Candidate |
| Exact differential kernel dimension (binary) | binaryOver_orbit_kernel_dimension | rank-nullity on the full 142-dimensional parameter space | Candidate; dimension three for all six binary points and any residue extension |
| First candidate corrections | EquationSymmetry.ideal_map, evaluation_comp, markedLocalEquiv | orientation of image/range witness; explicit polynomial hom extensionality; prime instances | Source review only |

The stronger weighted identity is useful beyond a cotangent bound. For a genuine
solution d over a ring R with residue map rho to a characteristic-two field,
let I be an ideal inside ker rho and suppose d is congruent to the integer
binary representative modulo I. Write delta for the perturbation. The integer
weights w(e) satisfy

    sum_e w(e) J_int(e,x) = 2 k(x),
    c = sum_e w(e) F_int(e)/2,   c mod 2 = 1.

The exact expansion of all equations gives

    2 (c + sum_x k(x) delta(x)) = -sum_e w(e) (Q_e(delta)+C_e(delta)).

The parenthesized coefficient is a unit when every residue-nonzero element
is a unit. Hence 2 belongs to I². This is independent of the characteristic
of R and permits any field extension of F2. It proves 2 in the square
of the maximal ideal of the actual integral ordered Brent scheme. It does
not itself prove 2=0 or exclude ramification index >=2.

The tangent equality also gives a concrete alternate closure route:
start with the universal solution modulo m. At step n, suppose the solution
is normalized to the integer binary point modulo m^n. Then 2 lies in
m^(2n) by the weighted identity. In particular it lies in m^(n+1),
so the next coefficient is a homogeneous tangent vector in
m^n/m^(n+1), a vector space over the residue field. Apply the actual
orbit tangent surjection to each coordinate of this vector space, lift
the resulting near-identity vertex matrices and term units, and remove
the perturbation by their inverse action. Repeat. Krull intersection
then gives 2=0 in the Noetherian local ring. For a DVR the argument
works with any residue extension and does not require a bound on
ramification. The square-zero module action and the normalization induction
are not yet implemented; do not report this outline as a Lean proof.

The manuscript's original regularity route still requires identification
of A/(2) with the special-fiber local ring and lifting a maximal-ideal
generator family across the quotient. A proof that a regular local ring
is a domain (or the alternate normalization induction above) must be
established rather than assumed. No arbitrary-ramification theorem is
claimed by this checkpoint.

Additional independent validation targets (after checking first checkpoint):
    lake env lean Brent/BinaryScheme/Universal.lean
    lake env lean Brent/Paper2/BinaryScheme/IntegralObstruction.lean
    lake env lean Brent/Paper2/BinaryScheme/IntegralLocalRing.lean
    lake env lean Brent/Paper2/BinaryScheme/OrbitTangent.lean

### Connected-action quotient automorphism candidate

Brent.BinaryScheme.ConnectedAction.act, unact, map_act, map_unact, coordinateEquiv,
evaluate_comp and localEquiv extend the earlier finite symmetry interface
to fixed invertible vertex matrices and term rescalings over arbitrary
coefficient rings. The proof applies the action to the universal ordered
point; it proves inverse maps on the actual quotient, including nilpotents.
This is the shared transport mechanism for the accurate rational DPS48
mark and lifted binary equivalences. The actual accurate-table certificate
has not yet been composed with this mechanism, and the lift of binary
matrix units to Z_(2) has not been formalized. All declarations are
source-level candidates pending Lean acceptance.

Additional target:
    lake env lean Brent/BinaryScheme/ConnectedSymmetry.lean

## Successor checkpoint: small-kernel regularity bridge

Added `Brent.BinaryScheme.maximalGenerators_le_of_small_kernel` and `regular_of_small_kernel`: lift a minimal spanning set from a surjective quotient, use the containment of the kernel in the maximal square, then apply Nakayama and dimension monotonicity. `integral_regular_of_specialization` applies this to the actual binary marked ring once a surjective reduction to `BinaryLocalRing p` with kernel `(2)` is constructed. The weighted obstruction already supplies the maximal-square condition. The reduction identification and `2 = 0` are still open; no kernel acceptance is claimed. Focused candidate cones now audit symmetry, tangent, integral obstruction and Gamma equivalence independently.

## Successor checkpoint: actual reduction modulo two

Added source candidates for the explicit coordinate-ring quotient by (2), its inverse from the universal point, the induced marked localization map and its exact kernel (2). The kernel proof clears an additional denominator when necessary; it does not assume localization injectivity. The new `actual_special_fiber` and `integral_binary_regular` connect this reduction to the previous small-kernel regularity bridge. Kernel acceptance and the subsequent argument establishing `2 = 0` (and unrestricted ramification obstruction) remain outstanding.

## Successor checkpoint: all-order parameter rigidity

`Brent.BinaryScheme.ParameterRigidity` provides source candidates for an alternative to the regular-local-domain theorem: a map of a Noetherian local ring to a power-series ring with a full normalized first jet and the matching cotangent upper bound is injective. The argument first lifts residue coefficients to show that the parameter lifts form a cotangent basis, applies Nakayama, and uses same-degree monomial coefficients and Krull intersection to kill the entire kernel. It does not assume a coefficient field in the integral ring. The remaining application must construct the map from the actual integral marked ring via the binary orbit germ and provide its normalized parameter lifts. No kernel acceptance is claimed.

## Successor checkpoint: unrestricted binary lift obstruction

Added the actual map from the affine orbit germ to the power-series ring, normalized lifts of every parameter from the certified independent orbit differential, and its composition with the marked integral reduction. The resulting `integral_two_eq_zero` invokes all-order parameter rigidity using the cotangent bound 139. `lift_two_eq_zero` uses the universal quotient and localization to transport this identity to any actual lift with a field-valued residue map and residue-unit condition, including arbitrary residue extensions. `no_mixed_characteristic_lift` excludes characteristic-zero targets. These are complete proof-route candidates in source, not kernel receipts; no declaration is marked verified until the relevant focused cone passes.
