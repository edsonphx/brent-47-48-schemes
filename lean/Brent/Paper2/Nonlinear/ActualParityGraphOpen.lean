import Brent.Paper2.Nonlinear.ActualParityReceivingCoefficients
import Brent.Paper2.Nonlinear.GraphParityOpen

/-! Complete the parity graph open for the unchanged marked physical
source. The remaining visible factor is forced by the already proved
original odd boundary numerator unit. No transformed receiving
compatibility or graph-open assumption is introduced. -/
namespace Brent.Paper2.Residual.ActualParityReceivingCoefficients
open Nonlinear Receiving PhysicalSource GraphReflection
open RelativeGraphSource (movingBase moving_marked)
noncomputable section

theorem original_T_minus_one_nonzero : movingBase.T-1≠0 := by
  intro hz
  apply odd_graph_numerator_nonzero
  change (movingBase.T-1)*(movingBase.z+2)*(movingBase.A+movingBase.T)*
    movingBase.physical.w*(movingBase.physical.w+movingBase.z)=0
  rw [hz]
  simp

/-- Every condition in the transformed physical graph open is
discharged from the original marked source. -/
theorem dual_graph_open : GraphOpen dualGraph :=
  GraphParityOpen.graph_open movingBase
    (ActualReflectedTarget.graphOpen movingBase moving_marked)
    original_T_minus_one_nonzero

/-- Both transformed boundary weights are now identified with no
remaining transformed-open premise. -/
theorem actual_dual_boundary_weights :
    OddReferenceCorrection.lambdaZero dualGraph = OddReferenceCorrection.dualZero movingBase ∧
      OddReferenceCorrection.lambdaOne dualGraph = OddReferenceCorrection.dualOne movingBase :=
  dual_boundary_weights dual_graph_open

end
end Brent.Paper2.Residual.ActualParityReceivingCoefficients
