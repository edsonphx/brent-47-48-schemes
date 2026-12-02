import Brent.Paper2.Closure
import Brent.Paper2.PackedField
import Brent.Paper2.Spectral.Recovery
import Brent.Paper2.Spectral.RootPolynomial
import Brent.Paper2.Nonlinear.InverseFactorCancellation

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
