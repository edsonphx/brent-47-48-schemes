import Brent.Paper2.Nonlinear.Agent95MarkedDefect1

/-! Canonical marked frontier for Paper 2.

The two remaining physical equations are expressed over the original
marked formal field. The forward implication does not reconstruct the
generic odd coefficient vector or the ordered-root odd numerator.
The reverse implication shows that these equations are necessary for
the receiving-compatibility step, not merely sufficient conditions.
No physical vanishing is inferred from an anchor computation. -/
namespace Brent.Paper2.Nonlinear.Agent111FinalIntegration
open Residual Receiving
open Agent33MarkedDescentFinal (Z)
open Agent72MarkedOdd (B C defect1)
noncomputable section

/-- Exact original marked receiving compatibility frontier. -/
theorem receiving_iff_marked_frontier :
    ActualPhysicalClosure.ReceivingCompatible ↔
      Commute Z B ∧ defect1=0 := by
  constructor
  · intro h
    have hZB : Commute Z B := h 4 6
    have hBC : Commute B C := h 6 7
    exact ⟨hZB,(Agent95MarkedDefect1.defect1_iff_original_commute hZB).mpr hBC⟩
  · rintro ⟨hZB,hd⟩
    exact ActualReceiverFinalComposition.receiving_of_two_commutes
      hZB ((Agent95MarkedDefect1.defect1_iff_original_commute hZB).mp hd)

/-- The shortest selected route from the physical marked equations.
This is conditional on their exact vanishing, not on a generic
rank, ruling, derivative, or root-specialization hypothesis. -/
theorem dimension_rank_of_marked_frontier
    (hZB : Commute Z B) (hd : defect1=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (receiving_iff_marked_frontier.mpr ⟨hZB,hd⟩)

end
end Brent.Paper2.Nonlinear.Agent111FinalIntegration
