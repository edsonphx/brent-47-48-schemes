import Brent.Paper2.CoefficientClosure
import Brent.Paper2.CoreData.Dictionary
import Brent.Paper2.CoreData.Section
import Brent.Paper2.Graph.MarkedBaseJacobian
import Brent.Paper2.Graph.MarkedBaseLines
import Brent.Paper2.Graph.RelativeDerivative
import Brent.Paper2.Graph.SimpleZero
import Brent.Paper2.GraphQuartic
import Brent.Paper2.MarkedGraph
import Brent.Paper2.PolyCertificate
import Brent.Paper2.GraphAlgebra.Basic
import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.Nonlinear.CommutatorIdentities

/-! Reproducible transitive axiom audit for the quadratic graph arithmetic,
modular determinant transport, universal commutator identities, exact polynomial
certificates, original core section data, and marked graph derivatives.

These results retain their explicit algebraic hypotheses. In particular,
this audit does not assert a physical receiving identity or the final
DPS48 dimension theorem.
-/

#check @Brent.Paper2.GraphAlgebra.eval_add
#check @Brent.Paper2.GraphAlgebra.eval_neg
#check @Brent.Paper2.GraphAlgebra.eval_scale
#check @Brent.Paper2.GraphAlgebra.eval_mul
#check @Brent.Paper2.GraphAlgebra.eval_norm
#check @Brent.Paper2.GraphAlgebra.eval_eq_of_coefficients
#check @Brent.Paper2.GraphAlgebra.inverse_of_norm_unit
#check @Brent.Paper2.GraphAlgebra.rational_eq_of_cross
#check @Brent.Paper2.GraphAlgebra.zero_of_cleared
#check @Brent.Paper2.Residual.ModularMinor.det_ne_zero_of_triangular_product
#check @Brent.Paper2.Residual.ModularMinor.det_int_ne_zero_of_modular
#check @Brent.Paper2.Residual.ModularMinor.det_rat_ne_zero_of_int
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.root_swap
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.cross_normalized
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.odd_normalized
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.commutes_bracket
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.odd_swap
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.donor_infinity
#check @Brent.Paper2.Nonlinear.CommutatorIdentities.trace_row

#print axioms Brent.Paper2.GraphAlgebra.eval_add
#print axioms Brent.Paper2.GraphAlgebra.eval_neg
#print axioms Brent.Paper2.GraphAlgebra.eval_scale
#print axioms Brent.Paper2.GraphAlgebra.eval_mul
#print axioms Brent.Paper2.GraphAlgebra.eval_norm
#print axioms Brent.Paper2.GraphAlgebra.eval_eq_of_coefficients
#print axioms Brent.Paper2.GraphAlgebra.inverse_of_norm_unit
#print axioms Brent.Paper2.GraphAlgebra.rational_eq_of_cross
#print axioms Brent.Paper2.GraphAlgebra.zero_of_cleared
#print axioms Brent.Paper2.Residual.ModularMinor.det_ne_zero_of_triangular_product
#print axioms Brent.Paper2.Residual.ModularMinor.det_int_ne_zero_of_modular
#print axioms Brent.Paper2.Residual.ModularMinor.det_rat_ne_zero_of_int
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.root_swap
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.cross_normalized
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.odd_normalized
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.commutes_bracket
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.odd_swap
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.donor_infinity
#print axioms Brent.Paper2.Nonlinear.CommutatorIdentities.trace_row

-- Brent.Paper2.CoefficientClosure
#check @Brent.Paper2.CoefficientClosure.coefficients_zero
#print axioms Brent.Paper2.CoefficientClosure.coefficients_zero
#check @Brent.Paper2.CoefficientClosure.linear_combination_zero
#print axioms Brent.Paper2.CoefficientClosure.linear_combination_zero
#check @Brent.Paper2.CoefficientClosure.remainders_zero
#print axioms Brent.Paper2.CoefficientClosure.remainders_zero
#check @Brent.Paper2.CoefficientClosure.pivot_factorization
#print axioms Brent.Paper2.CoefficientClosure.pivot_factorization
#check @Brent.Paper2.CoefficientClosure.frame_unique
#print axioms Brent.Paper2.CoefficientClosure.frame_unique
#check @Brent.Paper2.CoefficientClosure.two_root_coordinates
#print axioms Brent.Paper2.CoefficientClosure.two_root_coordinates

-- Brent.Paper2.CoreData.Dictionary
#check @Brent.Paper2.ActualCore.P
#print axioms Brent.Paper2.ActualCore.P
#check @Brent.Paper2.ActualCore.poly
#print axioms Brent.Paper2.ActualCore.poly
#check @Brent.Paper2.ActualCore.valueAtMark
#print axioms Brent.Paper2.ActualCore.valueAtMark
#check @Brent.Paper2.ActualCore.eval_poly
#print axioms Brent.Paper2.ActualCore.eval_poly

-- Brent.Paper2.CoreData.Section
#check @Brent.Paper2.ActualCore.table
#print axioms Brent.Paper2.ActualCore.table
#check @Brent.Paper2.ActualCore.modeIndex
#print axioms Brent.Paper2.ActualCore.modeIndex
#check @Brent.Paper2.ActualCore.modeIndex_lt
#print axioms Brent.Paper2.ActualCore.modeIndex_lt
#check @Brent.Paper2.ActualCore.index
#print axioms Brent.Paper2.ActualCore.index
#check @Brent.Paper2.ActualCore.pair
#print axioms Brent.Paper2.ActualCore.pair
#check @Brent.Paper2.ActualCore.num
#print axioms Brent.Paper2.ActualCore.num
#check @Brent.Paper2.ActualCore.den
#print axioms Brent.Paper2.ActualCore.den
#check @Brent.Paper2.ActualCore.markFactor
#print axioms Brent.Paper2.ActualCore.markFactor
#check @Brent.Paper2.ActualCore.anchorIndex
#print axioms Brent.Paper2.ActualCore.anchorIndex
#check @Brent.Paper2.ActualCore.anchor
#print axioms Brent.Paper2.ActualCore.anchor
#check @Brent.Paper2.ActualCore.anchor_injective
#print axioms Brent.Paper2.ActualCore.anchor_injective
#check @Brent.Paper2.ActualCore.denominator_values_nonzero
#print axioms Brent.Paper2.ActualCore.denominator_values_nonzero
#check @Brent.Paper2.ActualCore.den_at_mark
#print axioms Brent.Paper2.ActualCore.den_at_mark
#check @Brent.Paper2.ActualCore.eval_num
#print axioms Brent.Paper2.ActualCore.eval_num
#check @Brent.Paper2.ActualCore.anchor_table
#print axioms Brent.Paper2.ActualCore.anchor_table
#check @Brent.Paper2.ActualCore.anchor_constant
#print axioms Brent.Paper2.ActualCore.anchor_constant
#check @Brent.Paper2.ActualCore.corrected_pair
#print axioms Brent.Paper2.ActualCore.corrected_pair

-- Brent.Paper2.Graph.MarkedBaseJacobian
#check @Brent.Paper2.Graph.MarkedBaseLines.jacobian
#print axioms Brent.Paper2.Graph.MarkedBaseLines.jacobian
#check @Brent.Paper2.Graph.MarkedBaseLines.jacInv
#print axioms Brent.Paper2.Graph.MarkedBaseLines.jacInv
#check @Brent.Paper2.Graph.MarkedBaseLines.derivative_line
#print axioms Brent.Paper2.Graph.MarkedBaseLines.derivative_line
#check @Brent.Paper2.Graph.MarkedBaseLines.denominators_nonzero
#print axioms Brent.Paper2.Graph.MarkedBaseLines.denominators_nonzero
#check @Brent.Paper2.Graph.MarkedBaseLines.jacobian_binding
#print axioms Brent.Paper2.Graph.MarkedBaseLines.jacobian_binding
#check @Brent.Paper2.Graph.MarkedBaseLines.inverse_entries
#print axioms Brent.Paper2.Graph.MarkedBaseLines.inverse_entries
#check @Brent.Paper2.Graph.MarkedBaseLines.jacUnit
#print axioms Brent.Paper2.Graph.MarkedBaseLines.jacUnit
#check @Brent.Paper2.Graph.MarkedBaseLines.marked_jacobian_isUnit
#print axioms Brent.Paper2.Graph.MarkedBaseLines.marked_jacobian_isUnit

-- Brent.Paper2.Graph.MarkedBaseLines
#check @Brent.Paper2.Graph.MarkedBaseLines.P
#print axioms Brent.Paper2.Graph.MarkedBaseLines.P
#check @Brent.Paper2.Graph.MarkedBaseLines.mark
#print axioms Brent.Paper2.Graph.MarkedBaseLines.mark
#check @Brent.Paper2.Graph.MarkedBaseLines.line
#print axioms Brent.Paper2.Graph.MarkedBaseLines.line
#check @Brent.Paper2.Graph.MarkedBaseLines.lineZ
#print axioms Brent.Paper2.Graph.MarkedBaseLines.lineZ
#check @Brent.Paper2.Graph.MarkedBaseLines.lineQ
#print axioms Brent.Paper2.Graph.MarkedBaseLines.lineQ
#check @Brent.Paper2.Graph.MarkedBaseLines.lineK
#print axioms Brent.Paper2.Graph.MarkedBaseLines.lineK
#check @Brent.Paper2.Graph.MarkedBaseLines.linePencil
#print axioms Brent.Paper2.Graph.MarkedBaseLines.linePencil
#check @Brent.Paper2.Graph.MarkedBaseLines.lineG1
#print axioms Brent.Paper2.Graph.MarkedBaseLines.lineG1
#check @Brent.Paper2.Graph.MarkedBaseLines.lineG0
#print axioms Brent.Paper2.Graph.MarkedBaseLines.lineG0
#check @Brent.Paper2.Graph.MarkedBaseLines.num
#print axioms Brent.Paper2.Graph.MarkedBaseLines.num
#check @Brent.Paper2.Graph.MarkedBaseLines.den
#print axioms Brent.Paper2.Graph.MarkedBaseLines.den
#check @Brent.Paper2.Graph.MarkedBaseLines.coordinate
#print axioms Brent.Paper2.Graph.MarkedBaseLines.coordinate
#check @Brent.Paper2.Graph.MarkedBaseLines.eval_line
#print axioms Brent.Paper2.Graph.MarkedBaseLines.eval_line
#check @Brent.Paper2.Graph.MarkedBaseLines.fraction_binding
#print axioms Brent.Paper2.Graph.MarkedBaseLines.fraction_binding
#check @Brent.Paper2.Graph.MarkedBaseLines.slope
#print axioms Brent.Paper2.Graph.MarkedBaseLines.slope

-- Brent.Paper2.Graph.RelativeDerivative
#check @Brent.Paper2.Graph.RelativeDerivative.g1z
#print axioms Brent.Paper2.Graph.RelativeDerivative.g1z
#check @Brent.Paper2.Graph.RelativeDerivative.g0z
#print axioms Brent.Paper2.Graph.RelativeDerivative.g0z
#check @Brent.Paper2.Graph.RelativeDerivative.g1y
#print axioms Brent.Paper2.Graph.RelativeDerivative.g1y
#check @Brent.Paper2.Graph.RelativeDerivative.g0y
#print axioms Brent.Paper2.Graph.RelativeDerivative.g0y
#check @Brent.Paper2.Graph.RelativeDerivative.g1z_binding
#print axioms Brent.Paper2.Graph.RelativeDerivative.g1z_binding
#check @Brent.Paper2.Graph.RelativeDerivative.g0z_binding
#print axioms Brent.Paper2.Graph.RelativeDerivative.g0z_binding
#check @Brent.Paper2.Graph.RelativeDerivative.g1y_binding
#print axioms Brent.Paper2.Graph.RelativeDerivative.g1y_binding
#check @Brent.Paper2.Graph.RelativeDerivative.g0y_binding
#print axioms Brent.Paper2.Graph.RelativeDerivative.g0y_binding
#check @Brent.Paper2.Graph.RelativeDerivative.partialZ
#print axioms Brent.Paper2.Graph.RelativeDerivative.partialZ
#check @Brent.Paper2.Graph.RelativeDerivative.partialY
#print axioms Brent.Paper2.Graph.RelativeDerivative.partialY
#check @Brent.Paper2.Graph.RelativeDerivative.partialZ_exact
#print axioms Brent.Paper2.Graph.RelativeDerivative.partialZ_exact
#check @Brent.Paper2.Graph.RelativeDerivative.partialY_exact
#print axioms Brent.Paper2.Graph.RelativeDerivative.partialY_exact
#check @Brent.Paper2.Graph.RelativeDerivative.partialY_nonzero
#print axioms Brent.Paper2.Graph.RelativeDerivative.partialY_nonzero
#check @Brent.Paper2.Graph.RelativeDerivative.relative_slope
#print axioms Brent.Paper2.Graph.RelativeDerivative.relative_slope
#check @Brent.Paper2.Graph.RelativeDerivative.tangent_unique
#print axioms Brent.Paper2.Graph.RelativeDerivative.tangent_unique

-- Brent.Paper2.Graph.SimpleZero
#check @Brent.Paper2.Graph.no_reduced_square
#print axioms Brent.Paper2.Graph.no_reduced_square

-- Brent.Paper2.GraphQuartic
#check @Brent.Paper2.GraphQuartic.D
#print axioms Brent.Paper2.GraphQuartic.D
#check @Brent.Paper2.GraphQuartic.Dprime
#print axioms Brent.Paper2.GraphQuartic.Dprime
#check @Brent.Paper2.GraphQuartic.bezA
#print axioms Brent.Paper2.GraphQuartic.bezA
#check @Brent.Paper2.GraphQuartic.bezB
#print axioms Brent.Paper2.GraphQuartic.bezB
#check @Brent.Paper2.GraphQuartic.derivative_D
#print axioms Brent.Paper2.GraphQuartic.derivative_D
#check @Brent.Paper2.GraphQuartic.bezout
#print axioms Brent.Paper2.GraphQuartic.bezout
#check @Brent.Paper2.GraphQuartic.anchor_coprime
#print axioms Brent.Paper2.GraphQuartic.anchor_coprime
#check @Brent.Paper2.GraphQuartic.anchor_discriminant
#print axioms Brent.Paper2.GraphQuartic.anchor_discriminant
#check @Brent.Paper2.GraphQuartic.anchor_discriminant_graph
#print axioms Brent.Paper2.GraphQuartic.anchor_discriminant_graph

-- Brent.Paper2.MarkedGraph
#check @Brent.Paper2.MarkedGraph.rawP
#print axioms Brent.Paper2.MarkedGraph.rawP
#check @Brent.Paper2.MarkedGraph.rawQ
#print axioms Brent.Paper2.MarkedGraph.rawQ
#check @Brent.Paper2.MarkedGraph.had
#print axioms Brent.Paper2.MarkedGraph.had
#check @Brent.Paper2.MarkedGraph.rawEven
#print axioms Brent.Paper2.MarkedGraph.rawEven
#check @Brent.Paper2.MarkedGraph.rawOdd
#print axioms Brent.Paper2.MarkedGraph.rawOdd
#check @Brent.Paper2.MarkedGraph.entry00
#print axioms Brent.Paper2.MarkedGraph.entry00
#check @Brent.Paper2.MarkedGraph.entry01
#print axioms Brent.Paper2.MarkedGraph.entry01
#check @Brent.Paper2.MarkedGraph.entry10
#print axioms Brent.Paper2.MarkedGraph.entry10
#check @Brent.Paper2.MarkedGraph.entry11
#print axioms Brent.Paper2.MarkedGraph.entry11
#check @Brent.Paper2.MarkedGraph.regularEven
#print axioms Brent.Paper2.MarkedGraph.regularEven
#check @Brent.Paper2.MarkedGraph.regularOdd
#print axioms Brent.Paper2.MarkedGraph.regularOdd
#check @Brent.Paper2.MarkedGraph.even_eq
#print axioms Brent.Paper2.MarkedGraph.even_eq
#check @Brent.Paper2.MarkedGraph.odd_eq
#print axioms Brent.Paper2.MarkedGraph.odd_eq
#check @Brent.Paper2.MarkedGraph.even_reciprocal
#print axioms Brent.Paper2.MarkedGraph.even_reciprocal
#check @Brent.Paper2.MarkedGraph.marked_units
#print axioms Brent.Paper2.MarkedGraph.marked_units
#check @Brent.Paper2.MarkedGraph.marked_even
#print axioms Brent.Paper2.MarkedGraph.marked_even
#check @Brent.Paper2.MarkedGraph.marked_odd
#print axioms Brent.Paper2.MarkedGraph.marked_odd
#check @Brent.Paper2.MarkedGraph.marked_det_even
#print axioms Brent.Paper2.MarkedGraph.marked_det_even
#check @Brent.Paper2.MarkedGraph.marked_det_odd
#print axioms Brent.Paper2.MarkedGraph.marked_det_odd

-- Brent.Paper2.PolyCertificate
#check @Brent.Paper2.PolyCertificate.Term
#print axioms Brent.Paper2.PolyCertificate.Term
#check @Brent.Paper2.PolyCertificate.Sparse
#print axioms Brent.Paper2.PolyCertificate.Sparse
#check @Brent.Paper2.PolyCertificate.denote
#print axioms Brent.Paper2.PolyCertificate.denote
#check @Brent.Paper2.PolyCertificate.denote_nil
#print axioms Brent.Paper2.PolyCertificate.denote_nil
#check @Brent.Paper2.PolyCertificate.denote_cons
#print axioms Brent.Paper2.PolyCertificate.denote_cons
#check @Brent.Paper2.PolyCertificate.denote_append
#print axioms Brent.Paper2.PolyCertificate.denote_append
#check @Brent.Paper2.PolyCertificate.neg
#print axioms Brent.Paper2.PolyCertificate.neg
#check @Brent.Paper2.PolyCertificate.denote_neg
#print axioms Brent.Paper2.PolyCertificate.denote_neg
#check @Brent.Paper2.PolyCertificate.mulTerm
#print axioms Brent.Paper2.PolyCertificate.mulTerm
#check @Brent.Paper2.PolyCertificate.mul
#print axioms Brent.Paper2.PolyCertificate.mul
#check @Brent.Paper2.PolyCertificate.denote_mulTerm
#print axioms Brent.Paper2.PolyCertificate.denote_mulTerm
#check @Brent.Paper2.PolyCertificate.denote_mul
#print axioms Brent.Paper2.PolyCertificate.denote_mul
#check @Brent.Paper2.PolyCertificate.insert
#print axioms Brent.Paper2.PolyCertificate.insert
#check @Brent.Paper2.PolyCertificate.denote_insert
#print axioms Brent.Paper2.PolyCertificate.denote_insert
#check @Brent.Paper2.PolyCertificate.normal
#print axioms Brent.Paper2.PolyCertificate.normal
#check @Brent.Paper2.PolyCertificate.denote_normal
#print axioms Brent.Paper2.PolyCertificate.denote_normal
#check @Brent.Paper2.PolyCertificate.checkZero
#print axioms Brent.Paper2.PolyCertificate.checkZero
#check @Brent.Paper2.PolyCertificate.zero_of_checkZero
#print axioms Brent.Paper2.PolyCertificate.zero_of_checkZero
#check @Brent.Paper2.PolyCertificate.equality_of_checked_difference
#print axioms Brent.Paper2.PolyCertificate.equality_of_checked_difference
#check @Brent.Paper2.PolyCertificate.quotient_of_check
#print axioms Brent.Paper2.PolyCertificate.quotient_of_check
