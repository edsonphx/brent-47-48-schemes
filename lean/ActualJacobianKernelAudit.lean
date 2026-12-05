import Brent.Paper2.Geometry.ActualJacobianRank
import Brent.Paper2.BinaryLift

#print axioms Brent.Paper2.ActualJacobianKernel.orbit_evaluated_zero
#print axioms Brent.Paper2.ActualJacobianKernel.dense_evaluated_zero
#print axioms Brent.Paper2.ActualJacobianKernel.exact_checks
#print axioms Brent.Paper2.ActualJacobianKernel.kernel_product
#print axioms Brent.Paper2.ActualJacobianKernel.rank_mod3
#print axioms Brent.Paper2.ActualJacobianKernel.rank_rat
#print axioms Brent.Paper2.dps48_actual_jacobian_rank
#print axioms Brent.Paper2.ActualJacobianKernel.dense_binding
#print axioms Brent.Paper2.ActualJacobianKernel.original_eq_cached
#print axioms Brent.Paper2.Orbit.DPS48.rank_mod3

-- The replacement route checks the original coefficients through exact
-- right-inverse identities; audit the shared theorem and public conclusions.
#print axioms Brent.PackedRank.RightInverse.rank_lower
#print axioms Brent.Paper2.dps48_scaled_jacobian_rank_mod3
#print axioms Brent.Paper2.binary_jacobian_rank
#print axioms Brent.Paper2.Orbit.orbit_rank
#print axioms Brent.Paper2.residual_not_in_image
