import Brent.Paper2.Nonlinear.Agent69CommonPolynomialPole
import Brent.Paper2.Nonlinear.Agent66CompletionSingleAxis

/-! One-family companion-pole closure. Only the first odd slice
and its two off-diagonal blocks occur. The other root ordering is
recovered downstream by the existing exact root-swap theorem. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent69CommonPolynomial
open PhysicalSource CubicBalance SourceAffineBinding ActualMixedCubic
open ActualCrossReduction ActualGenericCrossRows ActualDonorCancellation
open Agent35CrossComplement Agent26CrossBoundary
open PhysicalReference (rulingRatio)
open Agent27RankSource (K base firstRoot secondRoot)
open Agent34PhysicalUnits
noncomputable section
local instance : DecidableEq K := Classical.decEq _

theorem singleAxis_of_commonPoly
    (hz : ∀ g : Fin 2,
      (actualCommonPoly base 0 g (CrossPolynomialOperator.other g)).map
        (Polynomial.evalRingHom firstRoot)=0) :
    Agent66Completion.SingleAxis := by
  have o := actual_openChart 0 0
  have hblock (g : Fin 2) := actualCommonPoly_zero_iff_blocks o 0 g
    (CrossPolynomialOperator.other g) (receiver_reference 0) (omega_nonzero 0)
      ordered_etaDen_nonzero actual_ccd_nonzero
  change leftMatrix base (orderedInput 0 0) firstRoot secondRoot 0 0=0
  have hh : ∀ g : Fin 2, blockAt
      (coefficients base (orderedInput 0 0) firstRoot secondRoot 0 0 0) g
        (CrossPolynomialOperator.other g)=0 := by
    intro g
    simpa only [coefficients,if_pos rfl] using (hblock g).1.mp (hz g)
  exact coefficient_zero_of_offBlocks o 0 0 0 hh

open Agent27RankGraph (baseFieldMap graphRoot graphOther graphCg)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase graphCg_binding physical_root_left)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem singleAxis_of_graph_pole
    (h0 : ∀ g : Fin 2, ∀ i j,
      (actualCommonPoly (physicalBase o) 0 g
        (CrossPolynomialOperator.other g) i j).eval (graphRoot o)=0)
    (h1 : ∀ g : Fin 2, ∀ i j,
      (actualCommonPoly (physicalBase o) 0 g
        (CrossPolynomialOperator.other g) i j).eval (graphOther o)=0)
    (hz : ∀ g : Fin 2,
      actualPole (physicalBase o) 0 g (CrossPolynomialOperator.other g)=0) :
    Agent66Completion.SingleAxis := by
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have ha := physical_root_left o
  unfold qscalar at ha
  have hp : graphRoot o*graphOther o= -(physicalBase o).A := by
    linear_combination graphRoot o*hs-ha
  have hL : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have hM : 1+rulingRatio (physicalBase o)*graphOther o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.right_den_ne o
  apply singleAxis_of_commonPoly
  intro g
  have hgraph := actual_zero_of_pole (physicalBase o) 0 g
    (CrossPolynomialOperator.other g) (graphRoot o) (graphOther o)
    (Agent31GraphRankLocal.distinct o) hs hp hL hM (h0 g) (h1 g) (hz g)
  have hg := agent54_actualCommonPoly_descend (baseFieldMap o) base 0 g
    (CrossPolynomialOperator.other g) hgraph
  rw [hg]
  simp

end
end Brent.Paper2.Nonlinear.Receiving.Agent69CommonPolynomial
