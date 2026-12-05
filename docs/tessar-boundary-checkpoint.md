# TESSAR detached candidate — LWH exact invariants

Parent: ef87f28ed67c57fe95963bf2e674ba0c54dfc39f. This commit is intentionally unreferenced by any new branch; BOSS may cherry-pick after coordination. No shared branch ref is updated. No Lean toolchain was available to this author; source candidates require actual kernel and axiom receipts.

- LwhWitnesses: 3,384 explicit signed-power-of-two monomial wedge certificates on the inherited coefficient tables. All checked independently by BigInt polynomial convolution. Rows split by mode and first term for bounded kernel work.
- All 144 cyclic traces (48 at each vertex) independently verified by exact polynomial multiplication. Trace weights are 1 or 2. Two fixed-term pair trace pole identities have direct coefficient certificates.
- The generic polynomial evaluation and matrix-product transfer lemmas bind the checks to the actual family over every field where 2 and t are nonzero. This covers characteristic zero and three.
- Still open: actual determinant coefficient endpoint bindings, Laurent-unit loop frame proofs, DVR homothety and arc selection, chart h-boundary and cross-span certificates, full surface closure, Agarwal original source authentication, parametrization proof. No full audit obligation is claimed closed by this commit alone.

## Second detached commit

The exact first-chart involution is bound to all 2,304 original factor coordinates by cross-multiplication. For 1-based indices 12,19,22,32 the mode-0 rescaling is (h+2)/h and mode-2 is its inverse, with negative signs in modes 1 and 2 for terms 12 and 32. All other factors are fixed (after the two transpositions). No nonzero pivot assumption is imposed. The product of the three scalars is one. The actual stored Y and T coordinates and their distinct involutions are formalized on the common denominator domains. All 2,304 coefficient identities were independently checked by BigInt polynomial multiplication; Lean kernel acceptance is pending. The Agarwal archived tables were independently matched at D(2), h=-1/2 and h=-3/2; their source table binding still needs Lean declarations.

## Third detached commit — actual loop frame inverse witnesses

Generated all fifteen left-inverse certificates by fraction-free polynomial elimination, using the actual cyclic loop numerator data. Each certificate has the form B(t) A(t)=c t^k I, c a signed power of 2. All 3,840 entries were independently checked by BigInt polynomial convolution. No determinant or interpolating oracle remains in these checks. The additional proof sources bind all 147 loop/product words to the stored family and derive actual matrix-unit linear combinations with coefficients in every subring containing t, its inverse and 1/2. Surface labels are the manuscript fixed-term frames. Still required: prove fixed-term support membership against actual surface definitions, transfer integrality under gauges to the inverse-image lattices, homothety over the DVR, parameter arc existence, and the h-boundary/cross-span components. Kernel status remains pending for all new TESSAR sources.

## Fourth detached commit — valuation frames

The new ValuationFrame candidate uses the actual Mathlib ValuationSubring structure. A smallest-valuation entry of a vertex gauge is selected by finite induction, using the valuation subring's total divisibility. Dividing by it makes every entry integral; the conjugated matrix units then imply integrality of every entry of the normalized inverse. FixedWords binds all frame labels and the two pole traces to the actual four supports, proves fixed-patch agreement, and derives t and t^{-1} integral together with vertex gauge homotheties for arbitrary integral valuation arcs under the genuine cyclic action. Unit trace also gives a reusable scalar-integrality lemma. This avoids assuming a principal-coordinate ideal and does not require discretely valued arcs. Remaining geometric obligations: the specializations after these homotheties, the chart h-endpoint and regular-parameter collision certificates, cross-span separation, arc existence and full closure. All source candidates remain uncompiled.

## Fifth detached commit — archived Agarwal table binding

The actual two archived NPZ arrays were decoded from their Git blob 9544b6952936710bf113afbd3f52f2d3d64c10fb. Per-mode denominators are [1,8,16] and [4,8,32]. The three comparisons have explicit term permutations and rational rescalings, with 6,912 exact factor identities and 144 product-one identities independently verified. The Lean candidate states complete rank-one summand equality, including tensor weights, for D(2) and the two replacement parameters. External authentication against the Zenodo source zip and kernel acceptance are still open.

## Sixth detached commit — actual endpoint determinants

The square-free coefficient of the determinant of a four-label pencil is reduced to the exact signed mixed products with four distinct labels. The six cleared mode coefficients, in vertex order, are (-2^17 t^4, 2^14 t^4, -2^6 t^2) and (2^17 t^4, -2^18 t^5, -2^10 t^5). Their products divided by (8t)^12 yield 2/t^2 and 512 t^2, respectively. The proofs explicitly reference the existing LwhInvariants.coef and invariant_act machinery, rather than a sampled determinant. Kernel acceptance remains pending.
