import Brent.Paper2.Nonlinear.Agent143DerivativeDescentPure
import Brent.Paper2.Nonlinear.Agent131WeightedRank

/-! Bind the pure-degree transport to the actual graph rank chart.
The only remaining cubic-degree premise is the cleared mixed identity,
not four independently assumed dual coefficient zeros. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent143DerivativeDescent
open PhysicalSource FirstJetPath Agent26CrossBoundary ActualCrossReduction
open PhysicalReference (rulingRatio)
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem graph_moving_cubic_pure_zero
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o)) :
    (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)).ccc=0 ∧
    (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)).ddd=0 :=
  moving_cubic_pure_zero (physicalBase o) op.graph.physical
    (CubicBalance.donorRefUnit _ op.graph.physical op.donor)
    (ActualRulingRatio.cgDen_ne _ op.graph) op.r
    (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o)
    op.refL op.refR op.gramL op.gramR

/-- This supplies the exact hDegree input of graph_first_derivative_zero
from the sole remaining mixed numerator identity. The graph pivot
certificate is consumed directly. -/
theorem graph_degree_of_mixed
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hm : ∀ s i j,
      let n := movingRaw (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      let q := movingCubic (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o)
      n.cdd*q.ccd=n.ccd*q.cdd) :
    ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0 := by
  intro s i j
  exact moving_reduced_degree_of_cubic_and_mixed _ _ _ _ 0 s i j
    (Agent52GraphPivot.graph_ccd_nonzero o)
    (graph_moving_cubic_pure_zero o op) (hm s i j)

end
end Brent.Paper2.Nonlinear.Receiving.Agent143DerivativeDescent
