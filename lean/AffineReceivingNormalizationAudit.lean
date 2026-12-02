import Brent.Paper2.Nonlinear.AffineReceivingNormalization

/-! Trust receipt for the standalone sparse affine normalization.
This audit does not assert the still-open actual first cross. -/
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.AffineReceivingNormalization.multiplier
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.AffineReceivingNormalization.even_zero
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.AffineReceivingNormalization.even_one
set_option pp.universes true in
#check @Brent.Paper2.Nonlinear.AffineReceivingNormalization.odd
#print axioms Brent.Paper2.Nonlinear.AffineReceivingNormalization.multiplier
#print axioms Brent.Paper2.Nonlinear.AffineReceivingNormalization.even_zero
#print axioms Brent.Paper2.Nonlinear.AffineReceivingNormalization.even_one
#print axioms Brent.Paper2.Nonlinear.AffineReceivingNormalization.odd
