import Brent.Paper2.Nonlinear.Agent54CommonQuadraticNaturality
import Brent.Paper2.Nonlinear.Agent38ComplementBindingElimination

/-! Consume the actual graph component and the actual generic
128-column elimination. The only remaining inputs are the two
graph evaluations and the left moving jet of each off-diagonal
common polynomial. All graph root, unit, cubic, field-embedding,
and generic elimination hypotheses are discharged here. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
open PhysicalSource ActualDonorCancellation
open Agent26CrossBoundary
open Agent27RankSource (K base firstRoot secondRoot)
open Agent27RankGraph (baseFieldMap graphRoot graphOther graphCg)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase graphCg_binding physical_root_left physical_root_right)
open Agent33MarkedDescentNaturality (mapGraph ratio_map)
open PhysicalReference (rulingRatio)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem agent54_graph_ratio :
    rulingRatio (physicalBase o)=Agent31GraphRankJet.p o := by
  rw [Agent31GraphRankCross.p_physical]
  exact (ratio_map (baseFieldMap o) base).symm

theorem agent54_graph_commonPoly_descend (h g : Fin 2)
    (h0 : ∀ i j, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g) i j).eval (graphRoot o)=0)
    (h1 : ∀ i j, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g) i j).eval (graphOther o)=0)
    (hj : ∀ i j, (commonJet
      (actualAxisData (physicalBase o) h g (CrossPolynomialOperator.other g))
      (rulingRatio (physicalBase o))
      (-(cg (physicalBase o).physical+
        (physicalBase o).A*rulingRatio (physicalBase o)))
      (graphRoot o)
      (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o))
      i j).snd=0) :
    actualCommonPoly base h g (CrossPolynomialOperator.other g)=0 := by
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have ha : qscalar (physicalBase o) (graphRoot o)=0 :=
    physical_root_left o
  have hd : qscalar (physicalBase o) (graphOther o)=0 :=
    physical_root_right o
  have hu : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have hz := agent54_commonPoly_zero_of_one_jet
    (physicalBase o) h g (CrossPolynomialOperator.other g)
    (graphRoot o) (graphOther o) (Agent31GraphRankLocal.distinct o)
    hs ha hd hu h0 h1 hj
  apply agent54_actualCommonPoly_descend (baseFieldMap o) base h g
    (CrossPolynomialOperator.other g)
  exact hz

/-- The four off-diagonal common quadratics suffice. Graph-only
vanishing is never imposed on the generic 128-column operator. -/
theorem agent54_crossZeros_of_graph_common_jet
    (h0 : ∀ h g : Fin 2, ∀ i j,
      (actualCommonPoly (physicalBase o) h g (CrossPolynomialOperator.other g)
        i j).eval (graphRoot o)=0)
    (h1 : ∀ h g : Fin 2, ∀ i j,
      (actualCommonPoly (physicalBase o) h g (CrossPolynomialOperator.other g)
        i j).eval (graphOther o)=0)
    (hj : ∀ h g : Fin 2, ∀ i j, (commonJet
      (actualAxisData (physicalBase o) h g (CrossPolynomialOperator.other g))
      (rulingRatio (physicalBase o))
      (-(cg (physicalBase o).physical+
        (physicalBase o).A*rulingRatio (physicalBase o)))
      (graphRoot o)
      (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o))
      i j).snd=0) :
    Agent33MarkedDescentChart.CrossZeros := by
  apply generic_crossZeros_of_commonPoly
  intro h g
  have hz := agent54_graph_commonPoly_descend o h g
    (h0 h g) (h1 h g) (hj h g)
  rw [hz]
  simp

end
end Brent.Paper2.Nonlinear.Receiving.Agent35CrossComplement
