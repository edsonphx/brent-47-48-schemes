import Brent.Paper2.Archive.Ambient.Projected

/-! Future kernel audit entry point. This file is intentionally not added to
the default targets. The code-only performance PR did not execute this audit.
-/
open Brent.Paper2.Archive

example (a b c : Fin 8) : AmbientChart.projectedCheck a b c = true :=
  AmbientChart.projected_checks a b c

#print axioms Brent.Paper2.Archive.AmbientChart.ProjectedSource.actual_targetNum_binding
#print axioms Brent.Paper2.Archive.AmbientChart.ProjectedSource.actual_targetDen_binding
#print axioms Brent.Paper2.Archive.AmbientChart.ProjectedBasis.denominator_binding
#print axioms Brent.Paper2.Archive.AmbientChart.ProjectedBasis.outer_binding
#print axioms Brent.Paper2.Archive.AmbientChart.ProjectedEval.residualValues_eq
#print axioms Brent.Paper2.Archive.AmbientChart.ProjectedCertificates.projected_of_values
#print axioms Brent.Paper2.Archive.AmbientChart.projected_checks
