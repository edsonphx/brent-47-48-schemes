# FAMILY_DEGENERATION detached candidate — LWH exact invariants

Parent: ef87f28ed67c57fe95963bf2e674ba0c54dfc39f. This commit is intentionally unreferenced by any new branch; BOSS may cherry-pick after coordination. No shared branch ref is updated. No Lean toolchain was available to this author; source candidates require actual kernel and axiom receipts.

- LwhWitnesses: 3,384 explicit signed-power-of-two monomial wedge certificates on the inherited coefficient tables. All checked independently by BigInt polynomial convolution. Rows split by mode and first term for bounded kernel work.
- All 144 cyclic traces (48 at each vertex) independently verified by exact polynomial multiplication. Trace weights are 1 or 2. Two fixed-term pair trace pole identities have direct coefficient certificates.
- The generic polynomial evaluation and matrix-product transfer lemmas bind the checks to the actual family over every field where 2 and t are nonzero. This covers characteristic zero and three.
- Still open: actual determinant coefficient endpoint bindings, Laurent-unit loop frame proofs, DVR homothety and arc selection, chart h-boundary and cross-span certificates, full surface closure, Agarwal original source authentication, parametrization proof. No full audit obligation is claimed closed by this commit alone.

## Second detached commit

The exact first-chart involution is bound to all 2,304 original factor coordinates by cross-multiplication. For 1-based indices 12,19,22,32 the mode-0 rescaling is (h+2)/h and mode-2 is its inverse, with negative signs in modes 1 and 2 for terms 12 and 32. All other factors are fixed (after the two transpositions). No nonzero pivot assumption is imposed. The product of the three scalars is one. The actual stored Y and T coordinates and their distinct involutions are formalized on the common denominator domains. All 2,304 coefficient identities were independently checked by BigInt polynomial multiplication; Lean kernel acceptance is pending. The Agarwal archived tables were independently matched at D(2), h=-1/2 and h=-3/2; their source table binding still needs Lean declarations.

## Third detached commit — actual loop frame inverse witnesses

Generated all fifteen left-inverse certificates by fraction-free polynomial elimination, using the actual cyclic loop numerator data. Each certificate has the form B(t) A(t)=c t^k I, c a signed power of 2. All 3,840 entries were independently checked by BigInt polynomial convolution. No determinant or interpolating oracle remains in these checks. The additional proof sources bind all 147 loop/product words to the stored family and derive actual matrix-unit linear combinations with coefficients in every subring containing t, its inverse and 1/2. Surface labels are the manuscript fixed-term frames. Still required: prove fixed-term support membership against actual surface definitions, transfer integrality under gauges to the inverse-image lattices, homothety over the DVR, parameter arc existence, and the h-boundary/cross-span components. Kernel status remains pending for all new FAMILY_DEGENERATION sources.

## Fourth detached commit — valuation frames

The new ValuationFrame candidate uses the actual Mathlib ValuationSubring structure. A smallest-valuation entry of a vertex gauge is selected by finite induction, using the valuation subring's total divisibility. Dividing by it makes every entry integral; the conjugated matrix units then imply integrality of every entry of the normalized inverse. FixedWords binds all frame labels and the two pole traces to the actual four supports, proves fixed-patch agreement, and derives t and t^{-1} integral together with vertex gauge homotheties for arbitrary integral valuation arcs under the genuine cyclic action. Unit trace also gives a reusable scalar-integrality lemma. This avoids assuming a principal-coordinate ideal and does not require discretely valued arcs. Remaining geometric obligations: the specializations after these homotheties, the chart h-endpoint and regular-parameter collision certificates, cross-span separation, arc existence and full closure. All source candidates remain uncompiled.

## Fifth detached commit — archived Agarwal table binding

The actual two archived NPZ arrays were decoded from their Git blob 9544b6952936710bf113afbd3f52f2d3d64c10fb. Per-mode denominators are [1,8,16] and [4,8,32]. The three comparisons have explicit term permutations and rational rescalings, with 6,912 exact factor identities and 144 product-one identities independently verified. The Lean candidate states complete rank-one summand equality, including tensor weights, for D(2) and the two replacement parameters. External authentication against the Zenodo source zip and kernel acceptance are still open.

## Sixth detached commit — actual endpoint determinants

The square-free coefficient of the determinant of a four-label pencil is reduced to the exact signed mixed products with four distinct labels. The six cleared mode coefficients, in vertex order, are (-2^17 t^4, 2^14 t^4, -2^6 t^2) and (2^17 t^4, -2^18 t^5, -2^10 t^5). Their products divided by (8t)^12 yield 2/t^2 and 512 t^2, respectively. The proofs explicitly reference the existing LwhInvariants.coef and invariant_act machinery, rather than a sampled determinant. Kernel acceptance remains pending.

## Seventh detached commit — primitive chart and h-boundary certificates

All four actual chart tables have been normalized on the 16-term core by the primitive polynomial gcd of every factor. The primitive vector degrees are at most two. Exact polynomial division gives q_s * g_{s,0}g_{s,1}g_{s,2}=d^3, with each tensor equal to P_0⊗P_1⊗P_2 / q_s. Every finite projective factor has an explicit two-coordinate Bezout certificate with nonzero integer constant. For every pair of core terms and every pair of modes, a selected one- or two-wedge certificate equals a nonzero integer times a power of the chart bad polynomial. All 1,440 certificates were independently checked by exact BigInt convolution. Only two use two wedge coordinates. The bad polynomial divides a witnessed q_s with nonzero scalar, so a zero of the bad polynomial forces a term pole. Reciprocal homogenization gives the exact cleared relation at infinity. Charts 2 and 4 have total factor degree equal to q degree for every term and explicit leading collision witnesses. Charts 1 and 3 have a witnessed term with positive pole order. These are candidate Lean sources; actual residue specialization, transport and cross-span binding, and closure-to-valuation-arc existence remain open. No CI was awaited or dispatched.

## Final detached continuation

The previously unconfirmed cross-transport commit was reconstructed and persisted as `5f6fabd201890cd46f2b0f7b7929e91684553b1d`. Twelve actual Laurent transport matrices have two-sided inverse certificates, with 6,144 coefficient identities. Each of the 128 chart/outsider pairs has two distinct-mode annihilator witnesses (256 exact identities), and the 48 omitted-core factors have explicit projective pullback certificates.

The subsequent candidate modules remove the former geometric proof interfaces:
- `ClosureValuation` constructs a valuation specialization from a polynomial-closure point using a prime of the pointwise parameter-function ring and Mathlib's `Ideal.image_subset_nonunits_valuationSubring`. No curve-selection or discreteness premise is postulated.
- `Residue` and `ChartResidue` prove the finite denominator and reciprocal parameter residue arguments using actual primitive-coordinate and weight identities.
- `ProjectiveBoundary` treats fixed-fixed, core-core, and moving-outsider pairs using the real cross-span certificates.
- `GaugeArc` absorbs the scalar homotheties into product-one scalars and proves the LWH valuation-arc statement.
- `SurfaceArc` derives chart tensor integrality by undoing the actual normalized gauges and two-sided Laurent transport, and applies the primitive limits and cross-span proofs.
- `ParameterField` lifts the actual parameter functions, inverses and group units through the field homomorphism constructed from a closure point.
- `BoundaryClosure` states the connected and finite-discrete affine-closure exclusions for the actual family and all four actual surfaces.

The final theorem candidates have no additional valuation-arc existence, integrality, collision, or denominator-limit hypotheses beyond the genuine parameter domains and membership in the affine polynomial closure. The new focused targets `family-degeneration-cross-transport` and `family-degeneration-boundary-closure` are registered in the detached closure matrix.

**Verification status:** these are uncompiled proof-source candidates, not kernel receipts. The environment has no Lean/Lake installation. No CI job was awaited or dispatched, and no branch ref was moved. The original Agarwal Zenodo ZIP could not be independently obtained: DNS/network access and the web record lookup failed. Archived-array equality and exact rational rescalings were independently verified, but external-source authentication is explicitly outstanding. All earlier kernel receipts belong to the inherited RATIONAL_FAMILIES sources, not the FAMILY_DEGENERATION continuation. BOSS should integrate the detached chain in a coordinated batch and resolve closure_groups.json against the then-current shared head.

