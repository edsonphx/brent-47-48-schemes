import Brent.Paper2.GraphAlgebra.Basic
import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.Nonlinear.CommutatorIdentities

/-! Reproducible transitive axiom audit for the quadratic graph arithmetic,
modular determinant transport, and universal commutator identities.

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
