import Brent.Paper2.Nonlinear.ActualParityGraphOpen
import Brent.Paper2.Nonlinear.ParityEtaCoefficients

/-! The original marked correction transports to the physical parity
chart with no new eta-denominator assumption. Exact rational values
are used only to certify nonzero elements of the original regular
source; every zero relation is an existing generic polynomial identity. -/
namespace Brent.Paper2.Residual.ActualParityEtaTransport
open Nonlinear Receiving PhysicalSource GraphReflection
open Receiving.OddReferenceCorrection Receiving.ParityEtaCoefficients
open Receiving.DonorDivisionActualCoefficients Receiving.EtaDivisionData
open ActualParityReceivingCoefficients
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
noncomputable section
local notation "b" => movingBase
local notation "p" => movingBase.physical
local notation "o" => ActualReflectedTarget.graphOpen movingBase moving_marked

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem slope_anchor : slope anchorBase = -6021/650 := by
  decide +kernel

theorem etaTrace_anchor : etaTrace anchorBase = 53331325727941/52629761703402 := by
  rw [etaTrace, slope_anchor, EtaArchive.correction_at_anchor 0,
    EtaArchive.correction_at_anchor 1, EtaArchive.correction_at_anchor 2,
    anchorEta_entries 0, anchorEta_entries 1, anchorEta_entries 2]
  norm_num [anchorBase]

theorem etaTrace_regular : RegularAt.At ctx (etaTrace b) (etaTrace anchorBase) :=
  RegularAt.add ctx
    (RegularAt.add ctx (ActualOddReceivingParameters.eta_regular 1)
      (RegularAt.mul ctx ActualOddReferenceCorrection.slope_regular
        (ActualOddReceivingParameters.eta_regular 0)))
    (RegularAt.mul ctx RelativeMovingRegular.A_regular
      (ActualOddReceivingParameters.eta_regular 2))

/-- Nonvanishing is certified in the original marked regular source. -/
theorem etaTrace_nonzero : etaTrace b≠0 :=
  ne_of_regular etaTrace_regular (by rw [etaTrace_anchor]; norm_num)

theorem original_eta_matrix : etaMatrix b=etaValue p :=
  eta_binding b o ActualOddElimination.etaDen_nonzero

/-- The source-specific trace coefficient is exactly the trace in
the polynomial parity certificate. -/
theorem etaTrace_physical : etaTrace b=parityTrace p := by
  have h0 := congrArg (fun M : M2 (K:=K) => M 0 0) original_eta_matrix
  have h1 := congrArg (fun M : M2 (K:=K) => M 0 1) original_eta_matrix
  have h2 := congrArg (fun M : M2 (K:=K) => M 1 0) original_eta_matrix
  change EtaArchive.correction b 0=etaValue p 0 0 at h0
  change EtaArchive.correction b 1=etaValue p 0 1 at h1
  change EtaArchive.correction b 2=etaValue p 1 0 at h2
  unfold etaTrace parityTrace
  rw [h0, h1, h2, slope_physical]
  rfl

/-- The transformed archived denominator is forced to be nonzero
by the original trace unit and the exact generic numerator identity. -/
theorem transformed_eta_den_nonzero : etaDen (parityInvolution p)≠0 := by
  intro hz
  apply etaTrace_nonzero
  rw [etaTrace_physical,
    parityTrace_formula p o.physical.z1 o.physical.A o.oddScalar
      odd_graph_numerator_nonzero ActualOddElimination.etaDen_nonzero, hz]
  simp

theorem dual_eta_den_nonzero : etaDen dualGraph.physical≠0 := by
  rw [dual_graph_physical]
  exact transformed_eta_den_nonzero

theorem dual_eta_matrix : etaMatrix dualGraph=etaValue (parityInvolution p) := by
  rw [eta_binding dualGraph dual_graph_open dual_eta_den_nonzero,
    dual_graph_physical]
  rfl

/-- Both actual eta-column coordinates satisfy the original physical
boundary transition law. All chart and eta units have been supplied. -/
theorem actual_eta_column_transport (i : Fin 2) :
    etaTrace b*etaMatrix dualGraph i 0 +
      (ParityBoundaryCoefficients.transition (parityInvolution p)*etaMatrix b) i 0=0 := by
  rw [etaTrace_physical, original_eta_matrix, dual_eta_matrix]
  exact column_transport p o.physical.z1 o.physical.A
    (DonorDivisionBoundary.xN_ne b o) o.oddScalar o.refl
    odd_graph_numerator_nonzero ActualOddElimination.etaDen_nonzero
    transformed_eta_den_nonzero i

end
end Brent.Paper2.Residual.ActualParityEtaTransport
