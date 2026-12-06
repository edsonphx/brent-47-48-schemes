# Spectral compatibility — publication obligations 40 and 47

Source checkpoint reviewed: 3c607778db1a05e5376972d8ee394009ba135a58.
All additions are isolated; no production dependencies or compiler settings
are modified. No compilation or CI receipt is claimed.

## Item 40: ordered spectral recovery

Manuscript paper.tex, lines 1218–1233, "Ordered recovery and conclusion."
The 32 manuscript anchors are the scalar slots ActualCore.anchor
(Fin 16 × Fin 2), with values from ActualCore.markFactor. They are not
the 32 full canonical left/right factor vectors. ActualCore.anchor_injective
and ActualCore.anchor_constant give the literal inventory and constant
source entries. The new theorem publication_ordered_recovery uses the
same common actual local cover for both eight-root families, proves that
the normalized Lagrange polynomial equals the coordinate projector,
compares the marked paired matrices entrywise, fixes every actual scalar
anchor by units, and recovers all raw ordered factor slots and aggregate
entries. Strict prime contraction and the nine-dimensional lower bound
remain in the conclusion.

Dependency chain: AbsoluteJointCover.exists_cover; RootPolynomial and
MatrixPolynomial; Projectors.projector_reference_entry; Marked.Recover0/1;
AbsoluteAnchoredFactors.factors_mark, factors_anchor, aggregate_recovered.
The source proof does not claim a fresh external archive receipt.

## Item 47: full-field nonlinear source compatibility

Manuscript paper.tex, lines 2310–2335 and the nonlinear appendix.
FullFieldCompatibility.original_receiving_commutators explicitly supplies
(0,2), (0,3), and (2,3), all with the original reference. The
full_generic_coefficients statement retains CrossZeros and OddZeros for
both physical graph choices; full_extension_commutators retains both
cross families and both odd--odd reference equations. The reduction
and cancellation retain original source maps, actual physical denominator
open, nonzero inverse-reference determinant and the ql and qo scalars.
The existing field-descent and receiving-compatibility proof is reused.

The *literal external coefficient inventory* still needs independent
authentication and entrywise comparison with source160.json,
graph162.json, weighted-skew189.json and the four correction pairs
and adjugate in (E1). The manuscript explicitly states that the twelve
source archives are external to the checkout; the original replay receipt
does not establish a new comparison with the Lean definitions. Do not
mark this portion closed without ORIGINIX's authenticated original
archive and exact bindings. The Lean source theorem is not a proof of
external-file identity.

## DonorPacked global DAG review

DonorPackedTactic checks definitional equality of the generated proof
against every original scalar goal and leaves the closed decision premise
to decide +kernel. DonorPackedBatch.slotTrees includes the remainder
after extracting every requested slot. The 164-slot inventory is not
assumed exhaustive: slots_zero_of_roots consumes the remainder too.
DonorPackedGlobal.checkForest_sound passes through canonical normalization
and the checked live replay; checkAt_sound_of_unpack uses the strict
content-scaled coefficient bound and support-box injection, preventing
signed radix cancellation. DonorPackedIndex checks exact keys, not just
hashes. DonorPackedDag's separate bounded memo path checks full tree
equality and radix before reuse. The packed global residual is a separate
candidate theorem, not a production substitution. Keep it separate until
its exact kernel receipt and axiom whitelist are available.

Focused future audit targets (BOSS only): SpectralCompatibilityPublicationAudit.lean,
DonorPackedGlobalFoundationAudit.lean, DonorPackedGlobalResidualAudit.lean.
No build was run for this change. Source-only candidates; no external
coefficient regeneration or kernel acceptance is asserted.
