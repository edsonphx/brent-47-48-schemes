import Brent.Paper2.Nonlinear.Agent49CrossRigidityFixedField
import Brent.Paper2.Nonlinear.Agent54CommonQuadraticGraphBridge
import Brent.Paper2.Nonlinear.Agent31GraphRankElimination

/-! Exact product-rule interface between the graph rank output and
the common numerator. The normalization scalar is allowed its full
first derivative. Only its nonzero constant is used for cancellation. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent49CrossRigidity
open PhysicalSource Agent35CrossComplement Agent26CrossBoundary
open FirstJetPath ActualDonorCancellation
open PhysicalReference (rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def axisJetBlock (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Matrix (Fin 4) (Fin 4) (DualNumber K) :=
  fun i j => physicalAxisJet b p l m h 0
    (Fin.ofNat 8 (4*g.val+i.val))
    (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+j.val))

theorem axisJetBlock_tangent_zero (b : GraphBase K) (p l m : K)
    (h g : Fin 2) (hz : actualDerivativeVector b p l m h g=0) :
    ∀ i j, (axisJetBlock b p l m h g i j).snd=0 := by
  intro i j
  have he := (axis_tangent_of_rank b p l m h g hz
    (Fin.ofNat 16 (4*i.val+j.val))).1
  fin_cases i <;> fin_cases j <;>
    simpa [axisJetBlock,physicalAxisDot] using he

/-- Retain the entire derivative of the clearing scalar. When the
common graph value and raw tangent vanish, the term containing
the scalar derivative vanishes by cancellation at the graph value. -/
theorem normalized_block_tangent_zero
    (O G : M4 (K:=K)) (a : Matrix (Fin 4) (Fin 4) (DualNumber K))
    (f : DualNumber K) (hf : f.fst≠0)
    (hval : ∀ i j, ((f • (dj O 0*a*dj G 0)) i j).fst=0)
    (htan : ∀ i j, (a i j).snd=0) :
    ∀ i j, ((f • (dj O 0*a*dj G 0)) i j).snd=0 := by
  let A : M4 (K:=K) := fun i j => (a i j).fst
  have ha : a=dj A 0 := by
    ext i j
    apply TrivSqZeroExt.ext
    · rfl
    · exact htan i j
  have he : f • (dj O 0*a*dj G 0)=
      dj (f.fst • (O*A*G)) (f.snd • (O*A*G)) := by
    rw [ha,dj_mul,dj_mul]
    simp
    cases f
    rw [dj_smul]
    simp
  have hz : O*A*G=0 := by
    ext i j
    have hh := hval i j
    rw [he] at hh
    change f.fst*(O*A*G) i j=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left hf
  intro i j
  rw [he,hz]
  simp [dj]

end

section Actual
open Agent27RankSource (K base firstRoot secondRoot)
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
open Agent49CrossRigidityFixedField
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def leftCommonJet (h g : Fin 2) :=
  commonJet (actualAxisData (physicalBase o) h g (CrossPolynomialOperator.other g))
    (rulingRatio (physicalBase o))
    (-(cg (physicalBase o).physical+(physicalBase o).A*rulingRatio (physicalBase o)))
    (graphRoot o) (rootDot (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o))

/-- The remaining physical dual identity is deliberately explicit:
it must bind the actual common quadratic to the actual reduced
axis, rather than postulating the vanishing of its tangent. -/
theorem crossZeros_of_graph_rank_and_binding
    (h0 : ∀ h g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (h1 : ∀ h g : Fin 2, (actualCommonPoly (physicalBase o) h g
      (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hrank : ∀ h g : Fin 2, Agent31GraphRankElimination.crossDerivative o h g=0)
    (f : Fin 2 → Fin 2 → DualNumber (L o))
    (hf : ∀ h g, (f h g).fst≠0)
    (hbind : ∀ h g : Fin 2, leftCommonJet o h g =
      f h g • (dj (block (Om (physicalBase o).physical) g) 0 *
        axisJetBlock (physicalBase o) (Agent31GraphRankJet.p o)
          (graphRoot o) (graphOther o) h g *
        dj (block (fixedGauge (physicalBase o)) (CrossPolynomialOperator.other g)) 0)) :
    Agent33MarkedDescentChart.CrossZeros := by
  apply generic_crossZeros_of_commonPoly
  intro h g
  have hs : graphRoot o+graphOther o= -cg (physicalBase o).physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have hp : graphRoot o*graphOther o= -(physicalBase o).A := by
    rw [← graphA_binding o]
    exact Agent27RankGraph.graph_product o
  have hD : 1+rulingRatio (physicalBase o)*graphRoot o≠0 := by
    rw [agent54_graph_ratio o]
    exact Agent31GraphRankJet.left_den_ne o
  have ht : ∀ i j, (leftCommonJet o h g i j).snd=0 := by
    rw [hbind h g]
    apply normalized_block_tangent_zero _ _ _ _ (hf h g)
    · intro i j
      rw [← hbind h g,leftCommonJet,commonJet_exact]
      change (actualCommonPoly (physicalBase o) h g
        (CrossPolynomialOperator.other g)).map (Polynomial.evalRingHom (graphRoot o)) i j=0
      rw [h0 h g]
      rfl
    · exact axisJetBlock_tangent_zero _ _ _ _ _ _ (hrank h g)
  have hz := actual_zero_of_left_jet (physicalBase o) h g
    (CrossPolynomialOperator.other g) (graphRoot o) (graphOther o)
    (Agent31GraphRankLocal.distinct o) hs hp hD (h0 h g) (h1 h g) ht
  have hg := generic_zero_of_graph_zero o h g (CrossPolynomialOperator.other g) hz
  rw [hg]
  simp

end Actual
end
end Brent.Paper2.Nonlinear.Receiving.Agent49CrossRigidity
