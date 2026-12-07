import Brent.Paper2.Nonlinear.SquareCrossEquivalence
import Brent.Paper2.Nonlinear.MarkedReceivingIntegration
import Brent.Paper2.Nonlinear.MarkedRows
import Brent.Paper2.Nonlinear.MarkedDivisibility
import Brent.Paper2.Geometry.ActualJacobianRank

/-!
Integration 2: explicit integration smoke test, not the release gate.
Baseline: 7e08553909d5c37cedd6aa3a65aef61186b4cc39.

From lean/ after the pinned dependencies are available:
  lake build +Brent.Paper2.Nonlinear.SquareCrossEquivalence +Brent.Paper2.Nonlinear.MarkedReceivingIntegration +Brent.Paper2.Nonlinear.MarkedRows +Brent.Paper2.Nonlinear.MarkedDivisibility
  lake env lean MarkedReceivingIntegrationAudit.lean

The umbrella Brent.lean does not directly import these modules.
Build the module targets, not just the audit file with missing oleans.
The ascriptions below check the intended types; the fully explicit
checks also expose implicit arguments. This file introduces no
public mathematical declarations and claims no physical vanishing.
Compilation and the allowed-axiom policy must be checked by CI.
-/

namespace Brent.Paper2
open Nonlinear Residual
open Nonlinear.MarkedDescentFinal (Z)
open Nonlinear.MarkedOdd (B C defect1)
open Nonlinear.MarkedCyclicClosure (slice defect)
open Residual.ActualReceiverCyclic (gen)
open Residual.RelativeSpectralCoordinates (rowData)

-- Check the existing boundaries against the original marked objects.
#check (SquareCrossEquivalence.square_iff_second_cross :
  Commute Z B → (Commute (gen^2) (slice 3) ↔ Commute Z C))

#check (MarkedReceivingIntegration.receiving_of_marked_cross_square_row :
  Commute Z B → Commute (gen^2) (slice 3) →
  rowData (defect 3) 0 = 0 → ActualPhysicalClosure.ReceivingCompatible)

#check (MarkedReceivingFrontier.receiving_iff_marked_frontier :
  ActualPhysicalClosure.ReceivingCompatible ↔ Commute Z B ∧ defect1 = 0)

#check (MarkedRows.four_entries_iff :
  rowData (defect 3) 0 = 0 ↔
    ∀ j : Fin 4, ActualReceiverRemainder.ev (MarkedRows.entry j) = 0)

#check (dps48_localDimension_eq_151 :
  ActualPhysicalClosure.ReceivingCompatible → ringKrullDim DPS48LocalRing = 151)

#check (dps48_dimension_and_rank :
  ActualPhysicalClosure.ReceivingCompatible →
    ringKrullDim DPS48LocalRing = 151 ∧ actualJacobian.rank = 2153)

#check (dps48_actual_jacobian_rank : actualJacobian.rank = 2153)

set_option pp.all true in
#check @MarkedReceivingIntegration.receiving_of_marked_cross_square_row
set_option pp.all true in
#check @dps48_dimension_and_rank
set_option pp.all true in
#check @dps48_actual_jacobian_rank

-- Transitive trust audit of the current conditional boundary only.
#print axioms Brent.Paper2.Nonlinear.SquareCrossEquivalence.square_iff_second_cross
#print axioms Brent.Paper2.Nonlinear.MarkedReceivingIntegration.receiving_of_marked_cross_square_row
#print axioms Brent.Paper2.Nonlinear.MarkedRows.four_entries_iff
#print axioms Brent.Paper2.Nonlinear.MarkedDivisibility.Quadratic.remainder_exact
#print axioms Brent.Paper2.Nonlinear.MarkedReceivingFrontier.receiving_iff_marked_frontier
#print axioms Brent.Paper2.dps48_localDimension_eq_151
#print axioms Brent.Paper2.dps48_dimension_and_rank
#print axioms Brent.Paper2.dps48_actual_jacobian_rank

end Brent.Paper2
