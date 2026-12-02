import Brent.Paper2.ActualGraph
import Brent.Paper2.Data
import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.RulingEuclid
import Brent.Paper2.Nonlinear.SkewProduct
import Brent.Paper2.Residual.InverseReplay
import Brent.Paper2.Spectral.BlockDilation
import Brent.Paper2.Residual.CertifiedInverse
import Brent.Paper2.Nonlinear.SmallDet
import Brent.Paper2.Nonlinear.SkewDet
import Brent.Paper2.Nonlinear.VertexData
import Brent.Paper2.Nonlinear.DonorInverse
import Brent.Paper2.Nonlinear.VertexFactorization
import Brent.Paper2.Nonlinear.WeightedCofactor
import Brent.Paper2.Nonlinear.PairingOpen
import Brent.Paper2.Nonlinear.PfaffianAdjugate
import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.OriginalTotal
import Brent.Paper2.Nonlinear.HomogeneousGraphParity
import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Brent.Paper2.Nonlinear.ReceivingAnchor
import Brent.Paper2.Nonlinear.EtaArchive
import Brent.Paper2.Nonlinear.EtaArchivePolynomialBinding
import Brent.Paper2.Nonlinear.Pairing0
import Brent.Paper2.Nonlinear.OddJetOperator

-- Explicit trust receipts for the repaired foundation modules. This is not
-- the unconditional public DPS48 release audit.
#print axioms Brent.Paper2.ActualGraph.odd_scalar_coeffs
#print axioms Brent.Paper2.ActualGraph.odd_reflection
#print axioms Brent.Paper2.variable_count_47
#print axioms Brent.Paper2.variable_count_48
#print axioms Brent.Paper2.equation_count
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.R
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.D
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.Om
#print axioms Brent.Paper2.Nonlinear.RulingEuclid.T_identity
#print axioms Brent.Paper2.Nonlinear.RulingEuclid.U_identity
#print axioms Brent.Paper2.Nonlinear.RulingEuclid.ruling_identity
#print axioms Brent.Paper2.Nonlinear.SkewProduct.quadratic
#print axioms Brent.Paper2.Nonlinear.SkewProduct.trace_identity
#print axioms Brent.Paper2.Nonlinear.SkewProduct.square_rewrite
#print axioms Brent.Paper2.Nonlinear.SkewProduct.uniform_inverse_numerator
#print axioms Brent.Paper2.Nonlinear.SkewProduct.gradient_numerator
#print axioms Brent.Paper2.Residual.InverseReplay.det_nonzero
#print axioms Brent.Paper2.Spectral.normFrame_normFrameInv
#print axioms Brent.Paper2.Spectral.normFrameInv_normFrame
#print axioms Brent.Paper2.Spectral.dilation_formula
#print axioms Brent.Paper2.Spectral.dilation_commute

#check @Brent.Paper2.Residual.InverseReplay.cachedInverse_eq
#check @Brent.Paper2.Residual.InverseReplay.adjInverse_left
#check @Brent.Paper2.Residual.InverseReplay.adjInverse_right
#check @Brent.Paper2.Residual.InverseReplay.certified_left
#check @Brent.Paper2.Residual.InverseReplay.certified_right
#check @Brent.Paper2.Residual.InverseReplay.certified_eq_nonsing
#check @Brent.Paper2.Residual.InverseReplay.certified_of_left
#check @Brent.Paper2.Residual.InverseReplay.certified_of_right
#print axioms Brent.Paper2.Residual.InverseReplay.cachedInverse_eq
#print axioms Brent.Paper2.Residual.InverseReplay.adjInverse_left
#print axioms Brent.Paper2.Residual.InverseReplay.adjInverse_right
#print axioms Brent.Paper2.Residual.InverseReplay.certified_left
#print axioms Brent.Paper2.Residual.InverseReplay.certified_right
#print axioms Brent.Paper2.Residual.InverseReplay.certified_eq_nonsing
#print axioms Brent.Paper2.Residual.InverseReplay.certified_of_left
#print axioms Brent.Paper2.Residual.InverseReplay.certified_of_right

#check @Brent.Paper2.Nonlinear.SmallDet.det3_eq
#check @Brent.Paper2.Nonlinear.SmallDet.det4_eq
#check @Brent.Paper2.Nonlinear.SmallDet.charpoly_formula
#check @Brent.Paper2.Nonlinear.SmallDet.coeff_eq
#print axioms Brent.Paper2.Nonlinear.SmallDet.det3_eq
#print axioms Brent.Paper2.Nonlinear.SmallDet.det4_eq
#print axioms Brent.Paper2.Nonlinear.SmallDet.charpoly_formula
#print axioms Brent.Paper2.Nonlinear.SmallDet.coeff_eq
#check @Brent.Paper2.Nonlinear.SkewProduct.pfaffian_square
#check @Brent.Paper2.Nonlinear.SkewProduct.second_coeff
#check @Brent.Paper2.Nonlinear.SkewProduct.row_sum
#check @Brent.Paper2.Nonlinear.SkewProduct.third_coeff
#check @Brent.Paper2.Nonlinear.SkewProduct.fourth_coeff
#check @Brent.Paper2.Nonlinear.SkewProduct.charpoly_square
#print axioms Brent.Paper2.Nonlinear.SkewProduct.pfaffian_square
#print axioms Brent.Paper2.Nonlinear.SkewProduct.second_coeff
#print axioms Brent.Paper2.Nonlinear.SkewProduct.row_sum
#print axioms Brent.Paper2.Nonlinear.SkewProduct.third_coeff
#print axioms Brent.Paper2.Nonlinear.SkewProduct.fourth_coeff
#print axioms Brent.Paper2.Nonlinear.SkewProduct.charpoly_square
#check @Brent.Paper2.Nonlinear.Vertex.Base.denom_pair
#check @Brent.Paper2.Nonlinear.Vertex.Base.det_eq
#check @Brent.Paper2.Nonlinear.Vertex.Base.primitive_binding
#print axioms Brent.Paper2.Nonlinear.Vertex.Base.denom_pair
#print axioms Brent.Paper2.Nonlinear.Vertex.Base.det_eq
#print axioms Brent.Paper2.Nonlinear.Vertex.Base.primitive_binding
#check @Brent.Paper2.Nonlinear.DonorInverse.numerator
#check @Brent.Paper2.Nonlinear.DonorInverse.inverse
#check @Brent.Paper2.Nonlinear.DonorInverse.coefficient_product
#check @Brent.Paper2.Nonlinear.DonorInverse.division_numerators
#print axioms Brent.Paper2.Nonlinear.DonorInverse.numerator
#print axioms Brent.Paper2.Nonlinear.DonorInverse.inverse
#print axioms Brent.Paper2.Nonlinear.DonorInverse.coefficient_product
#print axioms Brent.Paper2.Nonlinear.DonorInverse.division_numerators

#print axioms Brent.Paper2.Nonlinear.Vertex.q_factor
#print axioms Brent.Paper2.Nonlinear.Vertex.f_factor
#print axioms Brent.Paper2.Nonlinear.Vertex.W_factor
#print axioms Brent.Paper2.Nonlinear.Vertex.F_factor
#print axioms Brent.Paper2.Nonlinear.Vertex.D_factor
#print axioms Brent.Paper2.Nonlinear.Vertex.determinant_relation
#print axioms Brent.Paper2.Nonlinear.Vertex.det_factor
#print axioms Brent.Paper2.Nonlinear.Vertex.mixed_relation
#print axioms Brent.Paper2.Nonlinear.Vertex.trace_factor

#check @Brent.Paper2.Nonlinear.WeightedCofactor.adjugate_cancel_right
#check @Brent.Paper2.Nonlinear.WeightedCofactor.raw_cross_left_factor
#print axioms Brent.Paper2.Nonlinear.WeightedCofactor.adjugate_cancel_right
#print axioms Brent.Paper2.Nonlinear.WeightedCofactor.raw_cross_left_factor

-- Physical pairing units and the linear Pfaffian inverse numerator.
#check @Brent.Paper2.Nonlinear.PhysicalSource.flip_twice
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.flip_twice

#check @Brent.Paper2.Nonlinear.PhysicalSource.G_flip
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.G_flip

#check @Brent.Paper2.Nonlinear.PhysicalSource.UnitOpen.flip
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.UnitOpen.flip

#check @Brent.Paper2.Nonlinear.PhysicalSource.sourceDen_ne_zero
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.sourceDen_ne_zero

#check @Brent.Paper2.Nonlinear.PhysicalSource.omega_pf
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.omega_pf

#check @Brent.Paper2.Nonlinear.PhysicalSource.omega_det
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.omega_det

#check @Brent.Paper2.Nonlinear.PhysicalSource.omega_unit
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.omega_unit

#check @Brent.Paper2.Nonlinear.PfaffianAdjugate.left
#print axioms Brent.Paper2.Nonlinear.PfaffianAdjugate.left

#check @Brent.Paper2.Nonlinear.PfaffianAdjugate.right
#print axioms Brent.Paper2.Nonlinear.PfaffianAdjugate.right

#check @Brent.Paper2.Nonlinear.PfaffianAdjugate.adj_add
#print axioms Brent.Paper2.Nonlinear.PfaffianAdjugate.adj_add

#check @Brent.Paper2.Nonlinear.PfaffianAdjugate.skew_add
#print axioms Brent.Paper2.Nonlinear.PfaffianAdjugate.skew_add

#check @Brent.Paper2.Nonlinear.PfaffianAdjugate.pencil_inverse
#print axioms Brent.Paper2.Nonlinear.PfaffianAdjugate.pencil_inverse

-- Original archived eta coefficients and their polynomial bindings.
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.eval_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.eval_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f7_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f7_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f7_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f7_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f9_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f9_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f9_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f9_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f10_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f10_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f10_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f10_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f16_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f16_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f16_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f16_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f17_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f17_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f17_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f17_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f18_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f18_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f18_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f18_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.denomData_decode
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.denomData_decode
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.denomData_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.denomData_binding
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f7_factor
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f7_factor
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f9_factor
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.f9_factor
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.etaDen_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.etaDen_binding

-- Structural character-list decoding preserves each original archived string.
#check @Brent.Paper2.Nonlinear.DotSeparatedString.splitFuel_exact
#print axioms Brent.Paper2.Nonlinear.DotSeparatedString.splitFuel_exact
#check @Brent.Paper2.Nonlinear.DotSeparatedString.split_eq_splitOn
#print axioms Brent.Paper2.Nonlinear.DotSeparatedString.split_eq_splitOn
#check @Brent.Paper2.Nonlinear.DotSeparatedList.splitOn_eq_list
#print axioms Brent.Paper2.Nonlinear.DotSeparatedList.splitOn_eq_list
#check @Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.decode_eq_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaDivisionData.decode_eq_chars

-- Exact character representations of the original archived strings.
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.alphabet_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.alphabet_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f7_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f7_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f9_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f9_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f10_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f10_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f16_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f16_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f17_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f17_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f18_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.f18_chars
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.denomData_chars
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchiveCharacters.denomData_chars

-- Original total graph slices and their binding to the physical source.
#check @Brent.Paper2.Nonlinear.OriginalTotal.physicalBase
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.physicalBase
#check @Brent.Paper2.Nonlinear.OriginalTotal.lowerRow
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.lowerRow
#check @Brent.Paper2.Nonlinear.OriginalTotal.lower
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.lower
#check @Brent.Paper2.Nonlinear.OriginalTotal.upper
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.upper
#check @Brent.Paper2.Nonlinear.OriginalTotal.graphEven
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.graphEven
#check @Brent.Paper2.Nonlinear.OriginalTotal.graphOdd
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.graphOdd
#check @Brent.Paper2.Nonlinear.OriginalTotal.graph
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.graph
#check @Brent.Paper2.Nonlinear.OriginalTotal.mix
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.mix
#check @Brent.Paper2.Nonlinear.OriginalTotal.graphShift
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.graphShift
#check @Brent.Paper2.Nonlinear.OriginalTotal.shiftFromPhysical
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.shiftFromPhysical
#check @Brent.Paper2.Nonlinear.OriginalTotal.graph_shift_binding
#print axioms Brent.Paper2.Nonlinear.OriginalTotal.graph_shift_binding

-- Homogeneous graph identities and the original physical even-source factor.
#check @Brent.Paper2.Nonlinear.HomogeneousGraphParity.donor_quadric
#print axioms Brent.Paper2.Nonlinear.HomogeneousGraphParity.donor_quadric
#check @Brent.Paper2.Nonlinear.HomogeneousGraphParity.donor_cubic
#print axioms Brent.Paper2.Nonlinear.HomogeneousGraphParity.donor_cubic
#check @Brent.Paper2.Nonlinear.HomogeneousGraphParity.receiver_quadric
#print axioms Brent.Paper2.Nonlinear.HomogeneousGraphParity.receiver_quadric
#check @Brent.Paper2.Nonlinear.HomogeneousGraphParity.receiver_cubic
#print axioms Brent.Paper2.Nonlinear.HomogeneousGraphParity.receiver_cubic
#check @Brent.Paper2.Nonlinear.PhysicalSource.H_reduced_factor
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.H_reduced_factor

-- Physical receiving map and its exact rational anchor.
#check @Brent.Paper2.Nonlinear.Receiving.cache_eq
#print axioms Brent.Paper2.Nonlinear.Receiving.cache_eq
#check @Brent.Paper2.Nonlinear.Receiving.inv_left
#print axioms Brent.Paper2.Nonlinear.Receiving.inv_left
#check @Brent.Paper2.Nonlinear.Receiving.inv_right
#print axioms Brent.Paper2.Nonlinear.Receiving.inv_right
#check @Brent.Paper2.Nonlinear.Receiving.inv_of_left
#print axioms Brent.Paper2.Nonlinear.Receiving.inv_of_left
#check @Brent.Paper2.Nonlinear.Receiving.inv_of_right
#print axioms Brent.Paper2.Nonlinear.Receiving.inv_of_right
#check @Brent.Paper2.Nonlinear.Receiving.mixing_boundary
#print axioms Brent.Paper2.Nonlinear.Receiving.mixing_boundary
#check @Brent.Paper2.Nonlinear.Receiving.total_identity
#print axioms Brent.Paper2.Nonlinear.Receiving.total_identity
#check @Brent.Paper2.Nonlinear.Receiving.S_graph_value
#print axioms Brent.Paper2.Nonlinear.Receiving.S_graph_value
#check @Brent.Paper2.Nonlinear.Receiving.L_graph_value
#print axioms Brent.Paper2.Nonlinear.Receiving.L_graph_value
#check @Brent.Paper2.Nonlinear.Receiving.receiving_zero_coordinates
#print axioms Brent.Paper2.Nonlinear.Receiving.receiving_zero_coordinates
#check @Brent.Paper2.Nonlinear.Receiving.anchorEta_entries
#print axioms Brent.Paper2.Nonlinear.Receiving.anchorEta_entries
#check @Brent.Paper2.Nonlinear.Receiving.slot_trace
#print axioms Brent.Paper2.Nonlinear.Receiving.slot_trace
#check @Brent.Paper2.Nonlinear.Receiving.anchor_ruling
#print axioms Brent.Paper2.Nonlinear.Receiving.anchor_ruling
#check @Brent.Paper2.Nonlinear.Receiving.anchor_c
#print axioms Brent.Paper2.Nonlinear.Receiving.anchor_c
#check @Brent.Paper2.Nonlinear.Receiving.anchor_cg
#print axioms Brent.Paper2.Nonlinear.Receiving.anchor_cg
#check @Brent.Paper2.Nonlinear.Receiving.anchor_cubic
#print axioms Brent.Paper2.Nonlinear.Receiving.anchor_cubic
#check @Brent.Paper2.Nonlinear.Receiving.anchor_units
#print axioms Brent.Paper2.Nonlinear.Receiving.anchor_units
#check @Brent.Paper2.Nonlinear.Receiving.actual_anchor_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.actual_anchor_binding
#check @Brent.Paper2.Nonlinear.Receiving.rational_anchor_binding
#print axioms Brent.Paper2.Nonlinear.Receiving.rational_anchor_binding

-- Original eta archive, its rational anchor, and its physical numerator.
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchivePolynomialBinding.correction_matrix
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchivePolynomialBinding.correction_matrix
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchive.trace_zero
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchive.trace_zero
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchive.slots_at_anchor
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchive.slots_at_anchor
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchive.denominator_at_anchor
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchive.denominator_at_anchor
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchive.correction_at_anchor
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchive.correction_at_anchor
#check @Brent.Paper2.Nonlinear.Receiving.EtaArchive.source_at_anchor
#print axioms Brent.Paper2.Nonlinear.Receiving.EtaArchive.source_at_anchor

-- The original slice-zero pairing and its sparse source certificates.
#check @Brent.Paper2.Nonlinear.PhysicalSource.shifted_alternating_entry
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.shifted_alternating_entry
#check @Brent.Paper2.Nonlinear.PhysicalSource.H0_scalar
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.H0_scalar
#check @Brent.Paper2.Nonlinear.PhysicalSource.H1_scalar
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.H1_scalar
#check @Brent.Paper2.Nonlinear.PhysicalSource.omega_H0_sparse
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.omega_H0_sparse
#check @Brent.Paper2.Nonlinear.PhysicalSource.omega_H1_sparse
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.omega_H1_sparse
#check @Brent.Paper2.Nonlinear.PhysicalSource.even_gram_sparse
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.even_gram_sparse
#check @Brent.Paper2.Nonlinear.PhysicalSource.evenPairingGraphCoefficient_zero
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.evenPairingGraphCoefficient_zero
#check @Brent.Paper2.Nonlinear.PhysicalSource.evenPairingDefect_zero
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.evenPairingDefect_zero
#check @Brent.Paper2.Nonlinear.PhysicalSource.evenPairing_weighted_zero
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.evenPairing_weighted_zero
#check @Brent.Paper2.Nonlinear.PhysicalSource.pairing0_from_sparse
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.pairing0_from_sparse
#check @Brent.Paper2.Nonlinear.PhysicalSource.pairing0
#print axioms Brent.Paper2.Nonlinear.PhysicalSource.pairing0

-- Original modular cross roots and odd jet scalar values.
#check @Brent.Paper2.Nonlinear.CrossRuling.root_checks
#print axioms Brent.Paper2.Nonlinear.CrossRuling.root_checks
#check @Brent.Paper2.Nonlinear.CrossRuling.denominator_units
#print axioms Brent.Paper2.Nonlinear.CrossRuling.denominator_units
#check @Brent.Paper2.Nonlinear.OddJet.scalar_values
#print axioms Brent.Paper2.Nonlinear.OddJet.scalar_values
