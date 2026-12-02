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
open Agent33MarkedDescentFinal (Z normMatrix norm_nonzero)
open Agent72MarkedOdd (B C defect1)
open Agent95MarkedDefect1 (G G_binding)
noncomputable section

/-- Exact original marked receiving compatibility frontier. -/
theorem receiving_iff_marked_frontier :
    ActualPhysicalClosure.ReceivingCompatible ↔
      Commute Z B ∧ defect1=0 := by
  constructor
  · intro h
    have hZB : Commute Z B := h 4 6
    have hZC : Commute Z C := h 4 7
    have hBC : Commute B C := h 6 7
    have h2 : Z*Z*C=C*(Z*Z) := by
      calc
        Z*Z*C = Z*(Z*C) := by noncomm_ring
        _ = Z*(C*Z) := by rw [hZC.eq]
        _ = (Z*C)*Z := by noncomm_ring
        _ = (C*Z)*Z := by rw [hZC.eq]
        _ = C*(Z*Z) := by noncomm_ring
    have hn : Commute normMatrix C := by
      show normMatrix*C=C*normMatrix
      simp only [normMatrix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hZC.eq,h2]
    have hi := Agent65CyclicClosure.inverse_commutes normMatrix C norm_nonzero hn
    have hg : Commute G C := by
      show G*C=C*G
      rw [G_binding,neg_mul,mul_neg]
      congr 1
      calc
        (B*inv normMatrix)*C = B*(inv normMatrix*C) := by noncomm_ring
        _ = B*(C*inv normMatrix) := by rw [hi.eq]
        _ = (B*C)*inv normMatrix := by noncomm_ring
        _ = (C*B)*inv normMatrix := by rw [hBC.eq]
        _ = C*(B*inv normMatrix) := by noncomm_ring
    refine ⟨hZB,?_⟩
    rw [Agent95MarkedDefect1.defect1_exact hZB,hg.eq,sub_self,smul_zero]
  · rintro ⟨hZB,hd⟩
    exact ActualReceiverFinalComposition.receiving_of_two_commutes
      hZB (Agent95MarkedDefect1.commutes_of_defect1 hZB hd).1

/-- The shortest selected route from the physical marked equations.
This is conditional on their exact vanishing, not on a generic
rank, ruling, derivative, or root-specialization hypothesis. -/
theorem dimension_rank_of_marked_frontier
    (hZB : Commute Z B) (hd : defect1=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (receiving_iff_marked_frontier.mpr ⟨hZB,hd⟩)

end
end Brent.Paper2.Nonlinear.Agent111FinalIntegration
