import Brent.Paper2.ActualGraph
import Brent.Paper2.Data
import Brent.Paper2.Nonlinear.PhysicalSource
import Brent.Paper2.Nonlinear.RulingEuclid
import Brent.Paper2.Nonlinear.SkewProduct
import Brent.Paper2.Residual.InverseReplay
import Brent.Paper2.Spectral.BlockDilation

-- Explicit trust receipts for the repaired foundation modules. This is not
-- the public DPS48 release audit; the final API requires a separate release audit.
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
