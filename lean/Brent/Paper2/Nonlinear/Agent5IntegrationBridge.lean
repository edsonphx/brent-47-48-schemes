import Brent.Paper2.Nonlinear.Agent111FinalIntegration
import Brent.Paper2.Nonlinear.Agent76FinalClosureSquareRow

/-! # Agent 5: integration bridge (staging, not the final theorem)

This module isolates the exact composition needed after Agents 1/2,
3 and 4 supply their physical identities. All three inputs are
explicit. It is not a proof that any of these inputs holds.

Source reviewed against 81751ee7c65f08c8536152367a52eb442339cc0a.
Elaboration and transitive axiom audit remain to be performed.
Not imported by the public Brent umbrella until verification.

Dependency direction:
  first marked cross + second square + marked odd row
  -> Agent76 cyclic graded-row recovery
  -> Agent95 marked defect equivalence
  -> Agent111 receiving equivalence
  -> MovingCoreDimensionTransfer on DPS48LocalRing.

The independent rational Jacobian and tangent results are
Brent.Paper2.dps48_actual_jacobian_rank and
Brent.Paper2.dps48_tangent_dimension_rat.
-/
namespace Brent.Paper2.Nonlinear.Agent5IntegrationBridge

open Residual Receiving
open Agent33MarkedDescentFinal (Z)
open Agent72MarkedOdd (B C defect1)
open ActualReceiverCyclic (gen cyclic)
open Agent76FinalClosure (slice defect defect3_grade)
open RelativeSpectralCoordinates (rowData)

noncomputable section

/-- The remaining two odd inputs imply the original odd commutator.
The normalized matrices on both interfaces are definitionally equal. -/
theorem odd_commute_of_square_row
    (hs : Commute (gen^2) (slice 3))
    (hr : rowData (defect 3) 0 = 0) :
    Commute B C := by
  change Commute gen (slice 3)
  exact Agent76FinalClosure.commute_of_square_graded_row
    gen (slice 3) 0 cyclic defect3_grade hs hr

/-- Explicit staging interface: no physical vanishing is assumed
implicitly or asserted unconditionally. -/
theorem receiving_of_marked_cross_square_row
    (hx : Commute Z B)
    (hs : Commute (gen^2) (slice 3))
    (hr : rowData (defect 3) 0 = 0) :
    ActualPhysicalClosure.ReceivingCompatible := by
  have hBC : Commute B C := odd_commute_of_square_row hs hr
  have hd : defect1 = 0 :=
    (Agent95MarkedDefect1.defect1_iff_original_commute hx).mpr hBC
  exact Agent111FinalIntegration.receiving_iff_marked_frontier.mpr
    ⟨hx, hd⟩

end
end Brent.Paper2.Nonlinear.Agent5IntegrationBridge
