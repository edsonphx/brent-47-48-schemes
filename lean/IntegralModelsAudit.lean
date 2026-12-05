import Brent.Paper2.DPS48Closure
import Brent.Paper2.Geometry.MarkedRegularity
import Brent.Paper2.Integral
import Brent.Paper2.IntegralConsequences
import Brent.Paper2.IntegralPrimeModels
import Brent.Paper2.FieldModelGeometry
import Brent.Formal.TruncatedPolynomialComparison
import Lean.Util.CollectAxioms

/-! Check the seven required principal proof modules in an independent,
receipt-producing audit. The release's protected global trust checker
remains byte-identical to main and independently visits all Brent modules. -/

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.filter (fun name => name.getRoot == `Brent)
  let requiredModules : List Name := [
    `Brent.Paper2.DPS48Closure,
    `Brent.Paper2.Geometry.MarkedRegularity,
    `Brent.Paper2.Integral,
    `Brent.Paper2.IntegralConsequences,
    `Brent.Paper2.IntegralPrimeModels,
    `Brent.Paper2.FieldModelGeometry,
    `Brent.Formal.TruncatedPolynomialComparison]
  for required in requiredModules do
    unless modules.contains required do
      throwError "Missing required principal proof module {required}"
  logInfo "Required principal proof modules present."

#print axioms Brent.Paper2.IntegralConsequences.actual_models_of_embedding
#print axioms Brent.Paper2.IntegralPrimeModels.toRat_injective
#print axioms Brent.Paper2.IntegralPrimeModels.actual_local_models
#print axioms Brent.Paper2.IntegralPrimeModels.odd_prime_models
#print axioms Brent.Paper2.IntegralPrimeModels.three_padic_model
#print axioms Brent.Paper2.FieldModelGeometry.actual_special_dimension_and_regular
#print axioms Brent.Paper2.dps48_dimension_and_jacobian
#print axioms Brent.Paper2.dps48_regular
#print axioms Brent.Paper2.Integral.normal_elimination_exists
#print axioms Brent.Formal.TruncatedPolynomialComparison.finiteEquivOf_compatible
