import Brent.Paper2.Nonlinear.Agent131WeightedRank
import Brent.Paper2.Nonlinear.Agent104DerivativeClosureDescent
import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen

/-! Eliminate the independent chart, receiver, pairing, root-zero and
normalization hypotheses from the actual first-axis derivative route.
The remaining moving polynomial identities are explicitly retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent131WeightedRank
open PhysicalSource FirstJetPath Agent26CrossBoundary ActualCrossReduction
open Agent35CrossComplement Agent60CrossRulingJet
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem first_axis_of_graph_constants_and_moving_identities
    (hConst : ∀ g : Fin 2, ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g = 0)
    (hDegree : ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      n.ccc = 0 ∧ n.ccd = 0 ∧ n.cdd = 0 ∧ n.ddd = 0)
    (hDiagC : CubicReduction.eval
      (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o)) = 0)
    (hDiagRaw : ∀ s i j, (CubicReduction.eval
      (movingRaw (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd = 0)
    (hArchive : ∀ g : Fin 2, ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g) :
    (∀ g : Fin 2, Agent31GraphRankElimination.crossDerivative o 0 g = 0) ∧
      Agent66Completion.SingleAxis := by
  have op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) :=
    Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  have hL (g : Fin 2) := (common_roots_of_constant_vector o op hConst g).1
  have hM (g : Fin 2) := (common_roots_of_constant_vector o op hConst g).2
  have hrank : ∀ g : Fin 2, Agent31GraphRankElimination.crossDerivative o 0 g = 0 :=
    fun g => Agent104DerivativeClosure.graph_first_derivative_zero o op
      (Agent57GraphAxis.physical_graph_receiver o)
      (Agent57GraphAxis.physical_graph_omega o)
      hConst hDegree hDiagC hDiagRaw hL hM hArchive g
  exact ⟨hrank, Agent104DerivativeClosure.singleAxis_of_graph_derivative_and_archive
    o op (Agent57GraphAxis.physical_graph_omega o) hL hM hArchive hrank⟩

end
end Brent.Paper2.Nonlinear.Receiving.Agent131WeightedRank
