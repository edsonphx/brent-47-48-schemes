import Brent.Paper2.Nonlinear.ActualParityEtaCorrection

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
  ActualParityEtaCorrection.trace_regular

/-- Nonvanishing is certified in the original marked regular source. -/
theorem etaTrace_nonzero : etaTrace b≠0 :=
  ActualParityEtaCorrection.trace_nonzero

theorem original_eta_matrix : etaMatrix b=etaValue p :=
  ActualParityEtaCorrection.original_eta_matrix

/-- The source-specific trace coefficient is exactly the trace in
the polynomial parity certificate. -/
theorem etaTrace_physical : etaTrace b=parityTrace p :=
  ActualParityEtaCorrection.trace_physical

/-- The transformed archived denominator is forced to be nonzero
by the original trace unit and the exact generic numerator identity. -/
theorem transformed_eta_den_nonzero : etaDen (parityInvolution p)≠0 :=
  ActualParityEtaCorrection.dual_denominator_nonzero

theorem dual_eta_den_nonzero : etaDen dualGraph.physical≠0 :=
  ActualParityEtaCorrection.dual_graph_denominator_nonzero

theorem dual_eta_matrix : etaMatrix dualGraph=etaValue (parityInvolution p) :=
  ActualParityEtaCorrection.dual_eta_matrix

/-- Both actual eta-column coordinates satisfy the original physical
boundary transition law. All chart and eta units have been supplied. -/
theorem actual_eta_column_transport (i : Fin 2) :
    etaTrace b*etaMatrix dualGraph i 0 +
      (ParityBoundaryCoefficients.transition (parityInvolution p)*etaMatrix b) i 0=0 :=
  ActualParityEtaCorrection.actual_column_transport i

end
end Brent.Paper2.Residual.ActualParityEtaTransport
