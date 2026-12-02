import Brent.Paper2.Nonlinear.Agent3SquareCrossEquivalence
import Brent.Paper2.Nonlinear.Agent5IntegrationBridge
import Brent.Paper2.Nonlinear.Agent130MarkedRows
import Brent.Paper2.Nonlinear.Agent138MarkedDivisibility

/-!
Coordinator 2: explicit integration smoke test, not the release gate.
Baseline: 7e08553909d5c37cedd6aa3a65aef61186b4cc39.

From lean/ after the pinned dependencies are available:
  lake build +Brent.Paper2.Nonlinear.Agent3SquareCrossEquivalence +Brent.Paper2.Nonlinear.Agent5IntegrationBridge +Brent.Paper2.Nonlinear.Agent130MarkedRows +Brent.Paper2.Nonlinear.Agent138MarkedDivisibility
  lake env lean Agent5IntegrationAudit.lean

The umbrella Brent.lean does not directly import these modules.
Build the module targets, not just the audit file with missing oleans.
The ascriptions below check the intended types; the fully explicit
checks also expose implicit arguments. This file introduces no
public mathematical declarations and claims no physical vanishing.
Compilation and the allowed-axiom policy must be checked by CI.
-/

namespace Brent.Paper2
open Nonlinear Residual
open Nonlinear.Agent33MarkedDescentFinal (Z)
open Nonlinear.Agent72MarkedOdd (B C defect1)
open Nonlinear.Agent76FinalClosure (slice defect)
open Residual.ActualReceiverCyclic (gen)
open Residual.RelativeSpectralCoordinates (rowData)

-- Check the existing boundaries against the original marked objects.
#check (Agent3SquareCrossEquivalence.square_iff_second_cross :
  Commute Z B → (Commute (gen^2) (slice 3) ↔ Commute Z C))

#check (Agent5IntegrationBridge.receiving_of_marked_cross_square_row :
  Commute Z B → Commute (gen^2) (slice 3) →
  rowData (defect 3) 0 = 0 → ActualPhysicalClosure.ReceivingCompatible)

#check (Agent111FinalIntegration.receiving_iff_marked_frontier :
  ActualPhysicalClosure.ReceivingCompatible ↔ Commute Z B ∧ defect1 = 0)

#check (Agent130MarkedRows.four_entries_iff :
  rowData (defect 3) 0 = 0 ↔
    ∀ j : Fin 4, ActualReceiverRemainder.ev (Agent130MarkedRows.entry j) = 0)

#check (dps48_localDimension_eq_151 :
  ActualPhysicalClosure.ReceivingCompatible → ringKrullDim DPS48LocalRing = 151)

#check (dps48_dimension_and_rank :
  ActualPhysicalClosure.ReceivingCompatible →
    ringKrullDim DPS48LocalRing = 151 ∧ actualJacobian.rank = 2153)

#check (dps48_actual_jacobian_rank : actualJacobian.rank = 2153)

set_option pp.all true in
#check @Agent5IntegrationBridge.receiving_of_marked_cross_square_row
set_option pp.all true in
#check @dps48_dimension_and_rank
set_option pp.all true in
#check @dps48_actual_jacobian_rank

-- Transitive trust audit of the current conditional boundary only.
#print axioms Brent.Paper2.Nonlinear.Agent3SquareCrossEquivalence.square_iff_second_cross
#print axioms Brent.Paper2.Nonlinear.Agent5IntegrationBridge.receiving_of_marked_cross_square_row
#print axioms Brent.Paper2.Nonlinear.Agent130MarkedRows.four_entries_iff
#print axioms Brent.Paper2.Nonlinear.Agent138MarkedDivisibility.Quadratic.remainder_exact
#print axioms Brent.Paper2.Nonlinear.Agent111FinalIntegration.receiving_iff_marked_frontier
#print axioms Brent.Paper2.dps48_localDimension_eq_151
#print axioms Brent.Paper2.dps48_dimension_and_rank
#print axioms Brent.Paper2.dps48_actual_jacobian_rank

end Brent.Paper2
