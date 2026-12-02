import Brent.Paper2.Closure
import Brent.Paper2.PackedField
import Brent.Paper2.Spectral.Recovery
import Brent.Paper2.Spectral.RootPolynomial
import Brent.Paper2.Nonlinear.InverseFactorCancellation
import Brent.Paper2.Core
import Brent.Paper2.Geometry.CommonTotalFrame
import Brent.Paper2.Archive.SparseRat
import Brent.Paper2.Spectral.GraphTransport
import Brent.Paper2.Spectral.Riccati

/-! Focused transitive trust audit for foundational algebraic identities
and the inverse-factor algebra used by the direct first-cross route.

This audit does not assert actual receiving compatibility or the DPS48
dimension theorem.  The separate unconditional release audit remains the
acceptance gate for those public statements.
-/

#check @Brent.Paper2.Nonlinear.InverseFactorCancellation.inverse_factor_left
#check @Brent.Paper2.Nonlinear.InverseFactorCancellation.source_factor
#check @Brent.Paper2.Nonlinear.InverseFactorCancellation.inverse_factor_right
#check @Brent.Paper2.Nonlinear.InverseFactorCancellation.inverse_factor_eq

#print axioms Brent.Paper2.Closure.mulVec_zero_of_unit_det
#print axioms Brent.Paper2.Closure.normal_mem_of_projected_residual
#print axioms Brent.Paper2.Closure.ambient_ideal_eq
#print axioms Brent.Paper2.Closure.divided_membership
#print axioms Brent.Paper2.Closure.close_residuals
#print axioms Brent.PackedRank.value_add
#print axioms Brent.PackedRank.value_scale
#print axioms Brent.PackedRank.value_pack
#print axioms Brent.Paper2.Spectral.recover_slice
#print axioms Brent.Paper2.Spectral.RootPolynomial.omitted_eval_isUnit
#print axioms Brent.Paper2.Spectral.RootPolynomial.operator_eigen
#print axioms Brent.Paper2.Nonlinear.InverseFactorCancellation.inverse_factor_left
#print axioms Brent.Paper2.Nonlinear.InverseFactorCancellation.source_factor
#print axioms Brent.Paper2.Nonlinear.InverseFactorCancellation.inverse_factor_right
#print axioms Brent.Paper2.Nonlinear.InverseFactorCancellation.inverse_factor_eq

#print axioms Brent.Paper2.Core.evalAtMark_surjective
#print axioms Brent.Paper2.Core.dimension_nine
#print axioms Brent.Paper2.Geometry.strict_image_primes
#print axioms Brent.Paper2.Geometry.dim_ge_of_strict_below_chain
#print axioms Brent.Paper2.Geometry.dimension_of_strict_image
#print axioms Brent.Paper2.Geometry.core_nine_from_chain
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.annihilation
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.target
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.donor
#print axioms Brent.Paper2.Geometry.CommonTotalFrame.right_normalization
#print axioms Brent.Paper2.Archive.SparseRat.denote_nil
#print axioms Brent.Paper2.Archive.SparseRat.denote_cons
#print axioms Brent.Paper2.Archive.SparseRat.denote_append
#print axioms Brent.Paper2.Archive.SparseRat.denote_neg
#print axioms Brent.Paper2.Archive.SparseRat.ex_add
#print axioms Brent.Paper2.Archive.SparseRat.mono_mul
#print axioms Brent.Paper2.Archive.SparseRat.denote_mulTerm
#print axioms Brent.Paper2.Archive.SparseRat.denote_mul
#print axioms Brent.Paper2.Archive.SparseRat.mono_derivative
#print axioms Brent.Paper2.Archive.SparseRat.denote_derivative
#print axioms Brent.Paper2.Archive.SparseRat.denote_sums
#print axioms Brent.Paper2.Archive.SparseRat.denote_sumFin
#print axioms Brent.Paper2.Archive.SparseRat.denote_combineHead
#print axioms Brent.Paper2.Archive.SparseRat.denote_sortTerms
#print axioms Brent.Paper2.Archive.SparseRat.denote_collapse
#print axioms Brent.Paper2.Archive.SparseRat.zero_of_check
#print axioms Brent.Paper2.Archive.SparseRat.eval_mark

#print axioms Brent.Paper2.Spectral.block_mul
#print axioms Brent.Paper2.Spectral.block_one
#print axioms Brent.Paper2.Spectral.frameInv_frame
#print axioms Brent.Paper2.Spectral.frame_frameInv
#print axioms Brent.Paper2.Spectral.normFrame_normFrameInv
#print axioms Brent.Paper2.Spectral.normFrameInv_normFrame
#print axioms Brent.Paper2.Spectral.dilation_formula
#print axioms Brent.Paper2.Spectral.dilation_commute
#print axioms Brent.Paper2.Spectral.eliminate_blocks
#print axioms Brent.Paper2.Spectral.equations_of_commuting_blocks
#print axioms Brent.Paper2.Spectral.normalized_total_identities
#print axioms Brent.Paper2.Spectral.InvariantGraph.restrict_split
#print axioms Brent.Paper2.Spectral.InvariantGraph.split_intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.entry_zero_of_separation
#print axioms Brent.Paper2.Spectral.InvariantGraph.split_of_intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.coordinate_count
#print axioms Brent.Paper2.Spectral.InvariantGraph.graphInvariant_of_intertwines
#print axioms Brent.Paper2.Spectral.InvariantGraph.map_splitMatrix
#print axioms Brent.Paper2.Spectral.GraphTransport.block_eta
#print axioms Brent.Paper2.Spectral.GraphTransport.frame_col
#print axioms Brent.Paper2.Spectral.GraphTransport.col_diag
#print axioms Brent.Paper2.Spectral.GraphTransport.diag_col
#print axioms Brent.Paper2.Spectral.GraphTransport.inv_iff_col
#print axioms Brent.Paper2.Spectral.GraphTransport.transform_mul
#print axioms Brent.Paper2.Spectral.GraphTransport.transform_col
#print axioms Brent.Paper2.Spectral.GraphTransport.transform_invariant
#print axioms Brent.Paper2.Spectral.GraphTransport.inverse_chart
#print axioms Brent.Paper2.Spectral.GraphTransport.inverse_chart_recover
#print axioms Brent.Paper2.Spectral.bracket_eq_zero_of_commute
#print axioms Brent.Paper2.Spectral.linear_of_riccati
#print axioms Brent.Paper2.Spectral.riccati_product
#print axioms Brent.Paper2.Spectral.commute_of_unit_product
#print axioms Brent.Paper2.Spectral.transfer_commutator
#print axioms Brent.Paper2.Spectral.transfer_equation_of_commutation
#print axioms Brent.Paper2.Spectral.affine_graph_commute
