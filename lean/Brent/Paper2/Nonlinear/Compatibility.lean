import Brent.Paper2.Nonlinear.CrossCoefficient
import Brent.Paper2.Nonlinear.OddJetCoefficient
import Brent.Paper2.Nonlinear.OddRulingCoefficient
import Brent.Paper2.Nonlinear.CubicReduction
import Brent.Paper2.Nonlinear.SampleTransversality
import Brent.Paper2.Nonlinear.ModularRegularAt
import Brent.Paper2.Nonlinear.PhysicalReference
import Brent.Paper2.Nonlinear.DonorCompatibility

/-! Nonlinear compatibility implementation checkpoint.

The coefficient operators, residue-field transfer, exact cubic reduction,
and donor transfer are separate from the remaining source identities.
This import collects the modules for compilation; it does not assert
that the generic receiving commutators have already vanished.
-/
