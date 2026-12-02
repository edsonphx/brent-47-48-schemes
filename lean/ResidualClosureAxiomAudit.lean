import Brent.Paper2.Residual.CommutatorVariation
import Brent.Paper2.Residual.AugmentedRank
import Brent.Paper2.Residual.RationalReduction
import Brent.Paper2.Residual.Pullback

/-! Transitive trust audit for the residual compilation batch.

The checked statements retain their explicit algebraic hypotheses. This
audit does not assert an actual physical minor, receiving compatibility,
or the unconditional DPS48 dimension theorem.
-/

#check @Brent.Paper2.Residual.CommutatorVariation.perturbed_equations
#check @Brent.Paper2.Residual.AugmentedRank.augmented_zero_of_stack
#check @Brent.Paper2.Residual.AugmentedRank.close_augmented
#check @Brent.Paper2.Residual.RationalReduction.cleared_rat
#check @Brent.Paper2.Residual.RationalReduction.cleared_mod
#check @Brent.Paper2.Residual.RationalReduction.det_nonzero_of_binding
#check @Brent.Paper2.Residual.UnitMinor.unit_of_modular_minor
#check @Brent.Paper2.RelativeClosure.residuals_descend
#check @Brent.Paper2.Residual.Pullback.ordinary
#check @Brent.Paper2.Residual.Pullback.moving

#print axioms Brent.Paper2.Residual.CommutatorVariation.commutator_perturbation
#print axioms Brent.Paper2.Residual.CommutatorVariation.transfer_perturbation
#print axioms Brent.Paper2.Residual.CommutatorVariation.perturbed_equations

#print axioms Brent.Paper2.Residual.AugmentedRank.augmented_apply
#print axioms Brent.Paper2.Residual.AugmentedRank.e_zero_of_augmented_unit
#print axioms Brent.Paper2.Residual.AugmentedRank.augmented_zero_of_stack
#print axioms Brent.Paper2.Residual.AugmentedRank.close_augmented
#print axioms Brent.Paper2.Residual.AugmentedRank.application_columns
#print axioms Brent.Paper2.Residual.AugmentedRank.application_rows

#print axioms Brent.Paper2.Residual.RationalReduction.den_dvd
#print axioms Brent.Paper2.Residual.RationalReduction.denominator_good
#print axioms Brent.Paper2.Residual.RationalReduction.quotient_product
#print axioms Brent.Paper2.Residual.RationalReduction.cleared_rat
#print axioms Brent.Paper2.Residual.RationalReduction.cleared_mod
#print axioms Brent.Paper2.Residual.RationalReduction.det_nonzero
#print axioms Brent.Paper2.Residual.RationalReduction.det_nonzero_of_binding

#print axioms Brent.Paper2.RelativeClosure.factor_residuals
#print axioms Brent.Paper2.RelativeClosure.stack_eq_zero
#print axioms Brent.Paper2.RelativeClosure.close_stack
#print axioms Brent.Paper2.RelativeClosure.residuals_descend
#print axioms Brent.Paper2.RelativeClosure.ideal_descend

#print axioms Brent.Paper2.Residual.NormalizedTotal.normalized_difference
#print axioms Brent.Paper2.Residual.NormalizedTotal.total_binding

#print axioms Brent.Paper2.Residual.MixedStack.scaleFor_ne_zero
#print axioms Brent.Paper2.Residual.MixedStack.stack_zero
#print axioms Brent.Paper2.Residual.MixedStack.close

#print axioms Brent.Paper2.Residual.UnitMinor.marked_det_ne_zero
#print axioms Brent.Paper2.Residual.UnitMinor.unit_of_marked_minor
#print axioms Brent.Paper2.Residual.UnitMinor.unit_of_modular_minor

#print axioms Brent.Paper2.Residual.ModularMinor.det_ne_zero_of_triangular_product
#print axioms Brent.Paper2.Residual.ModularMinor.det_int_ne_zero_of_modular
#print axioms Brent.Paper2.Residual.ModularMinor.det_rat_ne_zero_of_int

#print axioms Brent.Paper2.Residual.Pullback.ordinary
#print axioms Brent.Paper2.Residual.Pullback.scalar_cancel
#print axioms Brent.Paper2.Residual.Pullback.moving
