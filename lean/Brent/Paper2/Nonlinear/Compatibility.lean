import Brent.Paper2.Nonlinear.CrossCoefficient
import Brent.Paper2.Nonlinear.OddJetCoefficient
import Brent.Paper2.Nonlinear.OddRulingCoefficient
import Brent.Paper2.Nonlinear.CubicReduction
import Brent.Paper2.Nonlinear.SampleTransversality
import Brent.Paper2.Nonlinear.ModularRegularAt
import Brent.Paper2.Nonlinear.PhysicalReference
import Brent.Paper2.Nonlinear.DonorCompatibility

import Brent.Paper2.Nonlinear.SourceResolvent
import Brent.Paper2.Nonlinear.DonorPolynomial
import Brent.Paper2.Nonlinear.DonorAlgebra
import Brent.Paper2.Nonlinear.GraphReflection
import Brent.Paper2.Nonlinear.ActualDonorCompatibility
import Brent.Paper2.Nonlinear.TransportDonor
import Brent.Paper2.Nonlinear.SourceEvenDet
import Brent.Paper2.Nonlinear.CubicBalance
import Brent.Paper2.Nonlinear.ActualCubic
import Brent.Paper2.Nonlinear.SourceReceiverBaseline
import Brent.Paper2.Nonlinear.ActualNumerators

/-! Nonlinear compatibility implementation checkpoint.

The actual complementary donor algebra, graph reflection, source
resolvent, cubic and numerator bindings are implemented. The
source-specific cross and odd diagonal identities, affine inverse
binding, coefficient row annihilation and common-ring sampling
lifts still have to be composed into receiving compatibility.
This entry point does not assert that those obligations are closed.
-/
