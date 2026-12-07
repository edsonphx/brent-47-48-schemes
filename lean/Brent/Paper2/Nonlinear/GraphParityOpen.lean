import Brent.Paper2.Nonlinear.PhysicalGraphGauge
import Brent.Paper2.Nonlinear.GraphParityPhysicalMatrices
import Brent.Paper2.Nonlinear.ParityGraphFrames

/-! The exact physical parity map preserves the complete graph open.
The two graph matrices and the two vertex frames are exchanged.
Every transformed denominator is proved nonzero before constructing
the transformed open, so no transformed-open premise is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphParityOpen
open PhysicalSource GraphReflection GraphParityMatrices
open GraphParityPhysicalMatrices ParityBoundaryCoefficients ParityGraphFrames
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The complete transformed graph open follows from the original
one and the visible odd diagonal factor `T-1`. -/
theorem graph_open (b : GraphBase K) (o : GraphOpen b) (htm : b.T-1≠0) :
    GraphOpen (graphParityInvolution b) := by
  let c := graphParityInvolution b
  have hphys : c.physical=parityInvolution b.physical :=
    graphParityInvolution_physical b o.plus o.minus o.physical.z1
  have u : UnitOpen c.physical :=
    graphParityInvolution_physical_open b o.physical o.plus o.minus
  have hm : c.A-c.T≠0 := by
    simpa [c, graphParityInvolution] using o.plus
  have ht : c.T+1≠0 := by
    simpa [c, graphParityInvolution, neg_sub, sub_eq_add_neg, add_comm]
      using neg_ne_zero.mpr htm
  have hF : F c.physical≠0 := by
    rw [hphys, F_transform b.physical o.physical.z1]
    exact div_ne_zero (neg_ne_zero.mpr o.oddScalar) (pow_ne_zero 8 o.physical.z1)
  have hl : lvN c.physical≠0 := by
    rw [hphys, lvN_transform b.physical o.physical.z1]
    exact div_ne_zero (neg_ne_zero.mpr o.refl) (pow_ne_zero 8 o.physical.z1)
  exact ⟨u,hm,ht,hF,hl⟩

end
end Brent.Paper2.Nonlinear.Receiving.GraphParityOpen
