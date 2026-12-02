import Brent.Paper2.Nonlinear.Agent49CrossRigidityClosure
import Brent.Paper2.Nonlinear.Agent66CompletionSingleAxis

/-! Agent 35: specialize the physical graph rigidity closure to the
first odd slice.  No second-slice cross equation or right-chart
generic elimination is required for SingleAxis. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent71SingleAxisJet
open PhysicalSource Agent35CrossComplement Agent26CrossBoundary
open FirstJetPath ActualDonorCancellation ActualCrossReduction
open PhysicalReference (rulingRatio)
open Agent27RankSource (K base firstRoot secondRoot)
open Agent34PhysicalUnits
open Agent49CrossRigidity
open Agent49CrossRigidityFixedField
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _

/-- Recover the actual generic axis from just the two parity
blocks of the first-slice common polynomial. -/
theorem singleAxis_of_first_common_polynomial_zero
    (hz : ∀ g : Fin 2, actualCommonPoly base 0 g
      (CrossPolynomialOperator.other g)=0) :
    Agent66Completion.SingleAxis := by
  have o := actual_openChart 0 0
  change leftMatrix base (orderedInput 0 0) firstRoot secondRoot 0 0=0
  apply coefficient_zero_of_offBlocks o 0 0 0
  intro g
  have h := (actualCommonPoly_zero_iff_blocks o 0 g
    (CrossPolynomialOperator.other g) (receiver_reference 0)
    (omega_nonzero 0) ordered_etaDen_nonzero actual_ccd_nonzero).1
  have he : (actualCommonPoly base 0 g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom firstRoot)=0 := by
    rw [hz g]
    simp
  simpa only [ActualGenericCrossRows.coefficients,if_pos rfl] using h.mp he

variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Exact first-slice closure after physical graph evaluation,
rank elimination and dual normalization. All physical premises are
explicit; the theorem does not assert that they have been proved. -/
theorem singleAxis_of_first_graph_rank_and_binding
    (h0 : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (h1 : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hrank : ∀ g : Fin 2, Agent31GraphRankElimination.crossDerivative o 0 g=0)
    (f : Fin 2 → DualNumber (L o))
    (hf : ∀ g : Fin 2, (f g).fst≠0)
    (hbind : ∀ g : Fin 2, leftCommonJet o 0 g =
      f g • (dj (block (Om (physicalBase o).physical) g) 0 *
        axisJetBlock (physicalBase o) (Agent31GraphRankJet.p o)
          (graphRoot o) (graphOther o) 0 g *
        dj (block (fixedGauge (physicalBase o)) (CrossPolynomialOperator.other g)) 0)) :
    Agent66Completion.SingleAxis := by
  apply singleAxis_of_first_common_polynomial_zero
  intro g
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have hp : graphRoot o*graphOther o= -(physicalBase o).A := by
    rw [← graphA_binding o]
    exact Agent27RankGraph.graph_product o
  have hD : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have ht : ∀ i j, (leftCommonJet o 0 g i j).snd=0 := by
    rw [hbind g]
    apply normalized_block_tangent_zero _ _ _ _ (hf g)
    · intro i j
      rw [← hbind g,leftCommonJet,commonJet_exact]
      change (actualCommonPoly (physicalBase o) 0 g
        (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o)) i j=0
      rw [h0 g]
      rfl
    · exact axisJetBlock_tangent_zero _ _ _ _ _ _ (hrank g)
  have hz := actual_zero_of_left_jet (physicalBase o) 0 g
    (CrossPolynomialOperator.other g) (graphRoot o) (graphOther o)
    (Agent31GraphRankLocal.distinct o) hs hp hD (h0 g) (h1 g) ht
  exact generic_zero_of_graph_zero o 0 g (CrossPolynomialOperator.other g) hz

end
end Brent.Paper2.Nonlinear.Receiving.Agent71SingleAxisJet
