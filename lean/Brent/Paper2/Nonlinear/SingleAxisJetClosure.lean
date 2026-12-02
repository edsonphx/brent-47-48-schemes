import Brent.Paper2.Nonlinear.CrossRigidityClosure
import Brent.Paper2.Nonlinear.OddSliceAxis

/-! Physical graph rigidity and fixed-field descent for either original
odd slice. The established first-slice interfaces are specializations
of the same characteristic-zero proof. -/
namespace Brent.Paper2.Nonlinear.Receiving.SingleAxisJet
open PhysicalSource CrossComplement CrossBoundary
open FirstJetPath ActualDonorCancellation ActualCrossReduction
open PhysicalReference (rulingRatio)
open RankSource (K base firstRoot secondRoot)
open OrderedCoverPhysicalUnits
open CrossRigidity
open CrossRigidityFixedField
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _

/-- Recover the actual generic axis from just the two parity
blocks of the selected odd-slice common polynomial. -/
theorem oddAxis_of_common_polynomial_zero (h : Fin 2)
    (hz : ∀ g : Fin 2, actualCommonPoly base h g
      (CrossPolynomialOperator.other g)=0) :
    WeightedCyclicCompletion.OddAxis h := by
  have o := actual_openChart 0 0
  change leftMatrix base (orderedInput 0 0) firstRoot secondRoot h 0=0
  apply coefficient_zero_of_offBlocks o h 0 0
  intro g
  have hblocks := (actualCommonPoly_zero_iff_blocks o h g
    (CrossPolynomialOperator.other g) (receiver_reference 0)
    (omega_nonzero 0) ordered_etaDen_nonzero actual_ccd_nonzero).1
  have he : (actualCommonPoly base h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom firstRoot)=0 := by
    rw [hz g]
    simp
  simpa only [ActualGenericCrossRows.coefficients,if_pos rfl] using hblocks.mp he

theorem singleAxis_of_first_common_polynomial_zero
    (hz : ∀ g : Fin 2, actualCommonPoly base 0 g
      (CrossPolynomialOperator.other g)=0) :
    WeightedCyclicCompletion.SingleAxis :=
  oddAxis_of_common_polynomial_zero 0 hz

variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Exact odd-slice closure after physical graph evaluation,
rank elimination and dual normalization. All physical premises are
explicit; the theorem does not assert that they have been proved. -/
theorem oddAxis_of_graph_rank_and_binding (h : Fin 2)
    (h0 : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (h1 : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hrank : ∀ g : Fin 2, GraphRankElimination.crossDerivative o h g=0)
    (f : Fin 2 → DualNumber (L o))
    (hf : ∀ g : Fin 2, (f g).fst≠0)
    (hbind : ∀ g : Fin 2, leftCommonJet o h g =
      f g • (dj (block (Om (physicalBase o).physical) g) 0 *
        axisJetBlock (physicalBase o) (GraphRankJet.p o)
          (graphRoot o) (graphOther o) h g *
        dj (block (fixedGauge (physicalBase o)) (CrossPolynomialOperator.other g)) 0)) :
    WeightedCyclicCompletion.OddAxis h := by
  apply oddAxis_of_common_polynomial_zero h
  intro g
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact RankGraph.graph_sum o
  have hp : graphRoot o*graphOther o= -(physicalBase o).A := by
    rw [← graphA_binding o]
    exact RankGraph.graph_product o
  have hD : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [graph_ratio o]
    exact GraphRankJet.left_den_ne o
  have ht : ∀ i j, (leftCommonJet o h g i j).snd=0 := by
    rw [hbind g]
    apply normalized_block_tangent_zero _ _ _ _ (hf g)
    · intro i j
      rw [← hbind g,leftCommonJet,commonJet_exact]
      change (actualCommonPoly (physicalBase o) h g
        (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o)) i j=0
      rw [h0 g]
      rfl
    · exact axisJetBlock_tangent_zero _ _ _ _ _ _ (hrank g)
  have hz := actual_zero_of_left_jet (physicalBase o) h g
    (CrossPolynomialOperator.other g) (graphRoot o) (graphOther o)
    (GraphRankLocal.distinct o) hs hp hD (h0 g) (h1 g) ht
  exact generic_zero_of_graph_zero o h g (CrossPolynomialOperator.other g) hz

theorem singleAxis_of_first_graph_rank_and_binding
    (h0 : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (h1 : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hrank : ∀ g : Fin 2, GraphRankElimination.crossDerivative o 0 g=0)
    (f : Fin 2 → DualNumber (L o))
    (hf : ∀ g : Fin 2, (f g).fst≠0)
    (hbind : ∀ g : Fin 2, leftCommonJet o 0 g =
      f g • (dj (block (Om (physicalBase o).physical) g) 0 *
        axisJetBlock (physicalBase o) (GraphRankJet.p o)
          (graphRoot o) (graphOther o) 0 g *
        dj (block (fixedGauge (physicalBase o)) (CrossPolynomialOperator.other g)) 0)) :
    WeightedCyclicCompletion.SingleAxis :=
  oddAxis_of_graph_rank_and_binding o 0 h0 h1 hrank f hf hbind

end
end Brent.Paper2.Nonlinear.Receiving.SingleAxisJet
