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
