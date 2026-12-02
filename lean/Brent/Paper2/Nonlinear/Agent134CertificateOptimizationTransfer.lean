import Brent.Paper2.Nonlinear.Agent134CertificateOptimizationOddJet
import Brent.Paper2.Nonlinear.Agent31GraphRankCross

/-! Integration surface for the rank-repair agents. The physical local
ring, residue homomorphism, coefficient rows, and weighted polynomial
divisibilities are unchanged. Only the finite-field rank proof is
replaced by the sound forward-pivot checker. -/
namespace Brent.Paper2.Nonlinear.Agent134CertificateOptimization
open scoped BigOperators
open CrossPolynomialOperator MvPolynomial
open WeightedCrossProjector (commonWeight)
open CrossRuling (F)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

section Transfer
variable {R K : Type*} [CommRing R] [Field K]

/-- Alternative to WeightedCrossRank.kernel, retaining the actual
polynomial quotient and every nonzero specialized common weight. -/
theorem weighted_kernel (s : R →+* F) (j : R →+* K)
    (hj : Function.Injective j) (a : Data R) (o g : Fin 2)
    (ha : a.map s = witness o) (v : Fin 160 → K)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160, v k • MvPolynomial.map j
        (WeightedCrossRank.weightedRow a g i k)) : v = 0 := by
  apply PolynomialRankTransfer.kernel_mod_equation s j hj
    (WeightedCrossRank.weightedRow a g) (polyCubic a) _
    rowIndex (point o) _ _ v hv
  · intro hz
    have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
    rw [eval_polyCubic, ha, cubic_witness, map_zero] at he
    exact cubic_nonzero_witness o he
  · intro i
    unfold point
    rw [eval_polyCubic, ha, cubic_witness]
    exact (RankWitnessCubic.Cross.all_points o (sampleIndex i)).1
  · intro w hw
    apply cross_kernel_zero o g w
    funext i
    let t := CrossRuling.points o (sampleIndex i)
    let weight := commonWeight (q (witness o).left t.1)
      (q (witness o).right t.2)
    have he := hw i
    simp only [point, WeightedCrossRank.weighted_eval, ha, witness_row,
      CrossCoefficient.witness_operator] at he
    change (∑ k : Fin 160, weight * CrossRuling.operator o g i k * w k) = 0 at he
    have hz : weight * ((CrossRuling.operator o g).mulVec w) i = 0 := by
      unfold Matrix.mulVec dotProduct
      rw [Finset.mul_sum]
      simpa only [mul_assoc] using he
    exact (mul_eq_zero.mp hz).resolve_left
      (WeightedCrossRank.sample_weight_ne o (sampleIndex i))

/-- Alternative to OddJet.generic_kernel, using the actual operator
binding instead of the old determinant/inverse certificate. -/
theorem oddJet_generic_kernel (o : Fin 2) (s : R →+* F)
    (j : R →+* K) (hj : Function.Injective j)
    (M : Matrix (Fin 1536) (Fin 448) R)
    (hs : M.map s = OddJet.operator o) (v : Fin 448 → K)
    (hv : (M.map j).mulVec v = 0) : v = 0 := by
  apply PolynomialRankTransfer.matrix_kernel s j hj M _ v hv
  intro w hw
  rw [hs] at hw
  exact oddJet_kernel_zero o w hw

end Transfer

section Graph
open Agent27RankGraph Agent31GraphRankLocal
noncomputable section
variable (o : Fin 2)

/-- Same signature as Agent31GraphRankCross.graph_cross_weighted_kernel,
with forward-pivot rank replay. No additional physical assumptions. -/
theorem graph_cross_weighted_kernel (g : Fin 2) (v : Fin 160 → L o)
    (hv : ∀ i, polyCubic (Agent31GraphRankCross.graphData o) ∣
      ∑ k : Fin 160, v k • WeightedCrossRank.weightedRow
        (Agent31GraphRankCross.graphData o) g i k) : v = 0 := by
  obtain ⟨a, he, hm⟩ := Agent31GraphRankCross.lift_data o
  apply weighted_kernel (residue o) (embed o) (embed_inj o) a o g hm v
  intro i
  simpa only [Agent27RankCoefficient.map_poly_cubic,
    Agent27RankCoefficient.map_weighted_row, he] using hv i

end
end Graph
end Brent.Paper2.Nonlinear.Agent134CertificateOptimization
