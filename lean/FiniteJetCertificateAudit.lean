import Brent.Paper2.JetCertificate.ArchiveAccessAudit
import Brent.Paper2.JetCertificate.OriginalRegeneration

/-! Dedicated audit entrypoint for items 46 and 53. Source commands are not
kernel receipts; execute on the frozen publication revision only. -/
#print axioms Brent.Paper2.JetCertificate.archivedRows_constant
#print axioms Brent.Paper2.JetCertificate.archivedRows_linear
#print axioms Brent.Paper2.JetCertificate.archivedRows_higher
#print axioms Brent.Paper2.JetCertificate.archived_coordinate_order
#print axioms Brent.Paper2.JetCertificate.archived_layout
#print axioms Brent.Paper2.JetCertificate.archived_word_present
#print axioms Brent.Paper2.JetCertificate.archived_coefficient_present
#print axioms Brent.Paper2.JetCertificate.words_count
#print axioms Brent.Paper2.JetCertificate.node_complete
#print axioms Brent.Paper2.JetCertificate.replayPlan_valid
#print axioms Brent.Paper2.JetCertificate.degreeEnvelope_lt
#print axioms Brent.Paper2.JetCertificate.tightRowsCheck_sound
#print axioms Brent.Paper2.JetCertificate.tensorValue_tight_bound
#print axioms Brent.Paper2.JetCertificate.tightPacked_implies_original
#print axioms Brent.Paper2.JetCertificate.decodeChunkList_get
#print axioms Brent.Paper2.JetCertificate.archiveChunkFactorRow_getD
#print axioms Brent.Paper2.JetCertificate.decodeNonzeroChunk_getD
#print axioms Brent.Paper2.JetCertificate.archiveChunkRowsCached_eq
#print axioms Brent.Paper2.JetCertificate.archiveChunkFactorRowCached_eq
#print axioms Brent.Paper2.JetCertificate.archiveReplayRows_eq
#print axioms Brent.Paper2.JetCertificate.checkNode_sound
#print axioms Brent.Paper2.JetCertificate.allNodesChecked
#print axioms Brent.Paper2.JetCertificate.combined_rank_mod3
#print axioms Brent.Paper2.JetCertificate.combined_rank_rat
#print axioms Brent.Paper2.JetCertificate.archived_constant_tensor
#print axioms Brent.Paper2.JetCertificate.archived_positive_residual
#print axioms Brent.Paper2.JetCertificate.archived_sixth_jet_int
#print axioms Brent.Paper2.JetCertificate.archived_sixth_jet_rat
#print axioms Brent.Paper2.JetCertificate.independent_sixth_order_certificate

-- Exact shared convolution and its connection to the original contraction.
#print axioms Brent.Paper2.JetCertificate.packedTensorWithFactors_eq_sum
#print axioms Brent.Paper2.JetCertificate.packedVWRows_getD
#print axioms Brent.Paper2.JetCertificate.cachedVW_eq
#print axioms Brent.Paper2.JetCertificate.packedTensorWithVW_eq
#print axioms Brent.Paper2.JetCertificate.positiveConvolutionCheck_sound

-- Item 53: exact reconstruction from the original seed, certified minor,
-- zero-gauge coordinates and lower-degree forcing. The existing audit
-- target now imports the complete regeneration proof dependency cone.
-- These declarations certify mathematical recovery, not an external
-- execution receipt or authentication of unrelated historical witnesses.
#print axioms Brent.Paper2.JetCertificate.lowerForcing_congr
#print axioms Brent.Paper2.JetCertificate.tensorValue_degree_split
#print axioms Brent.Paper2.JetCertificate.regenerate_congr_lower
#print axioms Brent.Paper2.JetCertificate.regenerate_of_exact_equations
#print axioms Brent.Paper2.JetCertificate.archived_zero_gauge_regenerated
#print axioms Brent.Paper2.JetCertificate.OriginalGauge.coefficient_zero
#print axioms Brent.Paper2.JetCertificate.OriginalGauge.factor_zero
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.colAt_injective
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.eqAt_injective
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.inverse_product
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.modular_det_ne_zero
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.rational_det_ne_zero
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.complement_covered
#print axioms Brent.Paper2.JetCertificate.OriginalPivot.original_degree_regenerated
#print axioms Brent.Paper2.JetCertificate.seedValue_eq_archived
#print axioms Brent.Paper2.JetCertificate.rebuild_prefix
#print axioms Brent.Paper2.JetCertificate.original_jet_regenerated
#print axioms Brent.Paper2.JetCertificate.archivedPolynomial_hom
#print axioms Brent.Paper2.JetCertificate.archivedPolynomial_sample
#print axioms Brent.Paper2.JetCertificate.original_regenerated_polynomial_unique
#print axioms Brent.Paper2.JetCertificate.original_regenerated_coefficients
