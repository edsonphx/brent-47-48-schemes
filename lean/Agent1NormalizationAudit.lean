import Brent.Paper2.Nonlinear.Agent1AffineNormalization

/-! Trust receipt for the standalone sparse affine normalization.
This audit does not assert the still-open actual first cross. -/
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.Agent1AffineNormalization.multiplier
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.Agent1AffineNormalization.even_zero
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.Agent1AffineNormalization.even_one
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.Agent1AffineNormalization.odd
#print axioms Brent.Paper2.Nonlinear.Agent1AffineNormalization.multiplier
#print axioms Brent.Paper2.Nonlinear.Agent1AffineNormalization.even_zero
#print axioms Brent.Paper2.Nonlinear.Agent1AffineNormalization.even_one
#print axioms Brent.Paper2.Nonlinear.Agent1AffineNormalization.odd
