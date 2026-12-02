import Brent.Paper2.Nonlinear.CrossPolynomialOperator
import Brent.Paper2.Nonlinear.WeightedCrossProjector

/-! Weighting a polynomial constraint by an affine scalar does not
change the archived rank witness, because the sampled scalars
are already certified nonzero. No generic regularity of q is needed,
and the quotient coefficients remain charged in PolynomialRankTransfer. -/
namespace Brent.Paper2.Nonlinear.WeightedCrossRank
open scoped BigOperators
open CrossPolynomialOperator
open MvPolynomial
open WeightedCrossProjector (commonWeight)
variable {R : Type*} [CommRing R]
open CrossRuling (F)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩

noncomputable def polyWeight (a : Data R) : MvPolynomial (Fin 2) R :=
  commonWeight (q (a.left.map C) (X 0)) (q (a.right.map C) (X 1))

noncomputable def weightedRow (a : Data R) (g : Fin 2) (i : Fin 96) (k : Fin 160) :
    MvPolynomial (Fin 2) R :=
  polyWeight a*polyRow a g i k

theorem weight_eval {S : Type*} [CommRing S] (f : R →+* S)
    (a : Data R) (c d : S) :
    eval ![c,d] (MvPolynomial.map f (polyWeight a))=
      commonWeight (q (a.left.map f) c) (q (a.right.map f) d) := by
  simp [polyWeight,commonWeight,q,Ref.map,eval_map]

theorem weighted_eval {S : Type*} [CommRing S] (f : R →+* S)
    (a : Data R) (g : Fin 2) (c d : S) (i : Fin 96) (k : Fin 160) :
    eval ![c,d] (MvPolynomial.map f (weightedRow a g i k))=
      commonWeight (q (a.left.map f) c) (q (a.right.map f) d)*
        row (a.map f) g c d i k := by
  simp only [weightedRow,map_mul,weight_eval,eval_polyRow]

theorem sample_weight_ne (o : Fin 2) (i : Fin 20) :
    commonWeight (q (witness o).left (CrossRuling.points o i).1)
      (q (witness o).right (CrossRuling.points o i).2)≠0 := by
  obtain ⟨_,hl,hr⟩ := RankWitnessCubic.Cross.all_points o i
  apply mul_ne_zero (pow_ne_zero 6 _) (pow_ne_zero 6 _)
  · change 1+(CrossRuling.leftRef o).s*(CrossRuling.points o i).1+
      (CrossRuling.leftRef o).b*(CrossRuling.points o i).1*(CrossRuling.points o i).1≠0
    exact hl
  · change 1+(CrossRuling.rightRef o).s*(CrossRuling.points o i).2+
      (CrossRuling.rightRef o).b*(CrossRuling.points o i).2*(CrossRuling.points o i).2≠0
    exact hr

/-- Same 160-column rank conclusion with weighted constraints.
This is not saturation of the generic cubic ideal: the actual
weighted polynomial divisibility is all that is required. -/
theorem kernel {K : Type*} [Field K]
    (s : R →+* F) (j : R →+* K) (hj : Function.Injective j)
    (a : Data R) (o g : Fin 2) (ha : a.map s=witness o)
    (v : Fin 160 → K)
    (hv : ∀ i, MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160,v k • MvPolynomial.map j (weightedRow a g i k)) : v=0 := by
  apply PolynomialRankTransfer.kernel_mod_equation s j hj (weightedRow a g)
    (polyCubic a) _ rowIndex (point o) _ _ v hv
  · intro hz
    have he := congrArg (eval (![1,0] : Fin 2 → F)) hz
    rw [eval_polyCubic,ha,cubic_witness,map_zero] at he
    exact cubic_nonzero_witness o he
  · intro i
    unfold point
    rw [eval_polyCubic,ha,cubic_witness]
    exact (RankWitnessCubic.Cross.all_points o (sampleIndex i)).1
  · intro w hw
    have hM : (CrossRuling.operator o g).mulVec w=0 := by
      funext i
      let t := CrossRuling.points o (sampleIndex i)
      let weight := commonWeight (q (witness o).left t.1)
        (q (witness o).right t.2)
      have he := hw i
      simp only [point,weighted_eval,ha,witness_row,
        CrossCoefficient.witness_operator] at he
      change (∑ k : Fin 160,weight*CrossRuling.operator o g i k*w k)=0 at he
      have hz : weight*((CrossRuling.operator o g).mulVec w) i=0 := by
        unfold Matrix.mulVec dotProduct
        rw [Finset.mul_sum]
        simpa only [mul_assoc] using he
      exact (mul_eq_zero.mp hz).resolve_left (sample_weight_ne o (sampleIndex i))
    apply Closure.mulVec_zero_of_unit_det (CrossRuling.minor o g)
      (Ne.isUnit (CrossRuling.minor_nonzero o g)) w
    funext i
    exact congrFun hM (CrossRuling.selected i)

/-- Multiplying any already established unweighted divisibility
by the common weight automatically supplies a weighted row. -/
theorem weight_existing {K : Type*} [Field K] (j : R →+* K)
    (a : Data R) (g : Fin 2) (i : Fin 96) (v : Fin 160 → K)
    (h : MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160,v k • MvPolynomial.map j (polyRow a g i k)) :
    MvPolynomial.map j (polyCubic a) ∣
      ∑ k : Fin 160,v k • MvPolynomial.map j (weightedRow a g i k) := by
  have he : (∑ k : Fin 160,v k • MvPolynomial.map j (weightedRow a g i k))=
      MvPolynomial.map j (polyWeight a)*
        (∑ k : Fin 160,v k • MvPolynomial.map j (polyRow a g i k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [weightedRow,map_mul,smul_eq_C_mul]
    ring
  rw [he,mul_comm]
  exact dvd_mul_of_dvd_left h _

end Brent.Paper2.Nonlinear.WeightedCrossRank
