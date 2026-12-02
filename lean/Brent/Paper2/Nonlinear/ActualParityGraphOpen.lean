import Brent.Paper2.Nonlinear.GraphOpenTransport
import Brent.Paper2.Nonlinear.ActualParityReceivingCoefficients

/-! The original formal source lies in the parity graph open. Exact
rational evaluation is used only to certify reference units; regular
transport supplies their nonvanishing throughout the original source. -/
namespace Brent.Paper2.Residual.ActualParityGraphOpen
open Nonlinear Receiving Receiving.GraphReflection RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked)
open ActualParityReceivingCoefficients (dualGraph)
noncomputable section

def parityMark : GraphBase Rat := graphParityInvolution anchorBase

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem parity_mark_open : GraphOpen parityMark := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

theorem parity_regular : GraphOpenTransport.BaseAt ctx dualGraph parityMark := by
  have hA := moving_marked.A
  have hT := moving_marked.T
  have hs := moving_marked.s
  have hr := moving_marked.r
  have hz := moving_marked.z
  have hy := moving_marked.y
  refine ⟨hA,RegularAt.neg ctx hT,hs,hr,?_,?_⟩
  · exact RegularAt.div ctx (RegularAt.neg ctx hz)
      (RegularAt.add ctx hz (RegularAt.one ctx)) (by decide +kernel)
  · exact RegularAt.div ctx
      (RegularAt.mul ctx hy (RegularAt.pow ctx (RegularAt.sub ctx hA hT) 2))
      (RegularAt.mul ctx (RegularAt.pow ctx (RegularAt.add ctx hA hT) 2)
        (RegularAt.add ctx hz (RegularAt.one ctx))) (by decide +kernel)

/-- All eleven open conditions of the transformed original graph
hold without any receiving compatibility or commutation premise. -/
theorem actual_graph_open : GraphOpen dualGraph :=
  GraphOpenTransport.graph_open ctx parity_regular parity_mark_open

/-- The parity boundary weights are now identified without the
previous transformed graph-open hypothesis. -/
theorem actual_boundary_weights :
    OddReferenceCorrection.lambdaZero dualGraph = OddReferenceCorrection.dualZero movingBase ∧
    OddReferenceCorrection.lambdaOne dualGraph = OddReferenceCorrection.dualOne movingBase :=
  ActualParityReceivingCoefficients.dual_boundary_weights actual_graph_open

end
end Brent.Paper2.Residual.ActualParityGraphOpen
