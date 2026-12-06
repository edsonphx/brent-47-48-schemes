import Brent.Paper2.Nonlinear.EtaEvaluationRegularity
import Brent.Paper2.Nonlinear.EtaAnchorCertificates
import Brent.Paper2.Residual.RelativeMovingRegular

/-! The same evaluation proof works over the actual formal receiving
source. The residue here is rational, not the modular generic mark. -/
namespace Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsMarkedEta
open Residual
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase)
open RelativeMovingRegular
open OrderedCoverPhysicalUnits (eta_eval_regular)
noncomputable section

def C : ModularRegularAt.Context Source K Rat :=
  ⟨ctx.emb,ctx.mark,ctx.inj,ctx.unit⟩

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem marked_eta_f9_regular :
    RegularAt.At ctx
      (Receiving.EtaArchive.eval ![movingBase.A,movingBase.T,movingBase.z,
        movingBase.physical.w] Receiving.EtaArchive.f9)
      (Receiving.EtaArchive.eval ![Receiving.anchorBase.A,Receiving.anchorBase.T,
        Receiving.anchorBase.z,Receiving.anchorBase.physical.w] Receiving.EtaArchive.f9) := by
  change ModularRegularAt.At C _ _
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact A_regular
  · exact T_regular
  · exact z_regular
  · exact w_regular

theorem marked_eta_den_regular :
    RegularAt.At ctx
      (Receiving.EtaArchive.denominator movingBase.A movingBase.T movingBase.s
        movingBase.r movingBase.z movingBase.physical.w)
      (Receiving.EtaArchive.denominator Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.s Receiving.anchorBase.r Receiving.anchorBase.z
        Receiving.anchorBase.physical.w) := by
  change ModularRegularAt.At C _ _
  unfold Receiving.EtaArchive.denominator
  apply eta_eval_regular
  intro i
  fin_cases i
  · exact s_regular
  · exact r_regular
  · exact A_regular
  · exact T_regular
  · exact z_regular
  · exact w_regular

theorem marked_eta_f9_unit :
    IsUnit (RegularAt.lift ctx marked_eta_f9_regular) := by
  apply ctx.unit
  rw [RegularAt.lift_mark]
  change Receiving.EtaArchive.factors Receiving.anchorBase.A Receiving.anchorBase.T
    Receiving.anchorBase.z Receiving.anchorBase.physical.w 9 ≠ 0
  rw [Receiving.EtaArchive.anchor_slot_factor_nine]
  norm_num

theorem marked_eta_den_unit :
    IsUnit (RegularAt.lift ctx marked_eta_den_regular) := by
  apply ctx.unit
  rw [RegularAt.lift_mark]
  exact Receiving.EtaArchive.anchor_eta_denominator_nonzero

end
end Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsMarkedEta
