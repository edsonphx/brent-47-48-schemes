import Brent.Paper2.FieldModelGeometry
import Brent.Formal.TruncatedPolynomialComparison
import Brent.Paper2.DPS48Closure
import Brent.Paper2.Geometry.MarkedRegularity
import Brent.Paper2.Residual.ActualPhysicalClosure

namespace Brent.Paper2.DPS48Release
theorem exactDimension : ringKrullDim DPS48LocalRing = 151 :=
  Brent.Paper2.dps48_local_dimension
theorem exactCombined :
    ringKrullDim DPS48LocalRing = 151 ∧ actualJacobian.rank = 2153 :=
  Brent.Paper2.dps48_dimension_and_jacobian
-- The public API keeps the original physical receiving family.
theorem exactReceiving : Residual.ActualPhysicalClosure.ReceivingCompatible :=
  Brent.Paper2.dps48_receiving_compatible
end Brent.Paper2.DPS48Release

#print axioms Brent.Paper2.DPS48Release.exactDimension
#print axioms Brent.Paper2.DPS48Release.exactCombined
#print axioms Brent.Paper2.DPS48Release.exactReceiving

#print axioms Brent.Paper2.dps48_receiving_compatible
#print axioms Brent.Paper2.dps48_local_dimension
#print axioms Brent.Paper2.dps48_dimension_and_jacobian
#print axioms Brent.Paper2.dps48_regular

-- These declarations establish the centered models and actual field local
-- dimension. They are not a claim of maximal-adic integral completion.
#print axioms Brent.Paper2.IntegralConsequences.actual_models_of_embedding
#print axioms Brent.Paper2.IntegralPrimeModels.toRat_injective
#print axioms Brent.Paper2.IntegralPrimeModels.normalized_map_rat
#print axioms Brent.Paper2.IntegralPrimeModels.models_of_integer_minor
#print axioms Brent.Paper2.IntegralPrimeModels.actual_local_models
#print axioms Brent.Paper2.IntegralPrimeModels.actual_rational_model
#print axioms Brent.Paper2.IntegralPrimeModels.actual_special_model
#print axioms Brent.Paper2.IntegralPrimeModels.odd_prime_models
#print axioms Brent.Paper2.IntegralPrimeModels.three_padic_model
#print axioms Brent.Paper2.FieldModelGeometry.actual_special_dimension_and_regular
#print axioms Brent.Formal.TruncatedPolynomialComparison.finiteEquiv
#print axioms Brent.Formal.TruncatedPolynomialComparison.compatible
#print axioms Brent.Formal.rectangular_cofinal
