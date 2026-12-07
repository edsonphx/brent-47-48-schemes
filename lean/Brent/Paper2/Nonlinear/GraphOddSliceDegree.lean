import Brent.Paper2.Nonlinear.MovingCrossMixedDegree

/-! The complete moving cross reduction has degree at most two for
both physical odd slices. The mixed relation is transported from the
generic characteristic-zero source, with the actual common pivot. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddSlice
open PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open PhysicalReference (rulingRatio)
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- No cubic-degree hypothesis remains for either original odd numerator. -/
theorem actual_reduced_degree (h s : Fin 2) (i j : Fin 8) :
    let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) h s i j
    n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0 := by
  let op := GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  exact DerivativeDescent.moving_reduced_degree_of_cubic_and_mixed
    (physicalBase o) (rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o) h s i j
    (GraphPivot.graph_ccd_nonzero o)
    (DerivativeDescent.graph_moving_cubic_pure_zero o op)
    (MovingReferenceTransport.actual_mixed_relation o h s i j)

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddSlice
