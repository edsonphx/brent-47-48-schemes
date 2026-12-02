import Brent.Paper2.Nonlinear.Agent104DerivativeClosureQuotient
import Brent.Paper2.Nonlinear.Agent71SingleAxisJetTransport
import Brent.Paper2.Nonlinear.Agent60CrossRulingGraphBridge
import Brent.Paper2.Nonlinear.Agent79JetProjectorRows

/-! Pack the physical quotient equations into the original 160
columns, retain the common weight, and differentiate the exact
polynomial divisibility. No division by the spectral weight is made
in the characteristic-zero cubic quotient. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
open PhysicalSource FirstJetPath Agent26CrossBoundary
open Agent59JetSpectral (movingData movingData_fst)
open Agent71SingleAxisJet
open Agent32OddInterior (polynomialJetAt polyJet_value_C polyJet_tangent_C
  jet_divisibility_constant_zero)
open CrossPolynomialOperator CrossProjectorBinding
open ActualGenericCrossRows (evalEntries rowAction contraction index
  swap_action left_action right_action)
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

section Ring
variable {T : Type*} [CommRing T]

theorem weighted_point_row (s : CrossCoefficient.Sample T)
    (v : Fin 160 → T) (w : T)
    (hS : s.q • evalEntries s v 0+s.K.mulVec (evalEntries s v 1)=0)
    (hL : w • s.P.mulVec (evalEntries s v 0)=0)
    (hM : w • s.Q.mulVec (evalEntries s v 1)=0)
    (i : Fin 48) :
    w*(∑ j : Fin 160,CrossCoefficient.pointRow s i j*v j)=0 := by
  rw [contraction]
  change w*rowAction s (evalEntries s v) i=0
  let t : Fin 3 := ⟨i.val/16,by have hi := i.isLt; omega⟩
  let e : Fin 16 := Fin.ofNat 16 i.val
  have hi : index t e=i := by
    apply Fin.ext
    simp [index,t,e,Fin.val_ofNat] <;> omega
  rw [← hi]
  have ht : t=0 ∨ t=1 ∨ t=2 := by fin_cases t <;> simp
  rcases ht with ht | ht | ht
  · rw [ht,swap_action,hS]
    simp
  · rw [ht,left_action]
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hL e
  · rw [ht,right_action]
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun hM e

theorem mapped_coefficient_five (f : JP K →+* T)
    (n : CubicReduction.Coeff (DualNumber K))
    (h : n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0) :
    f (coefficientPoly n)=
      ∑ k : Fin 5,CrossCoefficient.mon (f (MvPolynomial.X 0))
        (f (MvPolynomial.X 1)) k*f (MvPolynomial.C (fiveDual n k)) := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  simp [coefficientPoly,CubicReduction.eval,CubicReduction.mapCoeff,
    h0,h1,h2,h3,CrossCoefficient.mon,fiveDual,Fin.sum_univ_succ] <;> ring

/-- Each quotient evaluation is exactly the corresponding entry
of the physical first-slice coefficient vector. -/
theorem mapped_first_entry (f : JP K →+* T) (b : GraphBase K)
    (p l m : K) (g s : Fin 2) (e : Fin 16)
    (hDegree : ∀ s i j,
      let n := movingReduced b p l m 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0) :
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    evalEntries (sample a g c d)
      (fun j => f (MvPolynomial.C (firstPacked b p l m g j))) s e=
      vec (offBlock (mappedReduced f b p l m 0 s) g) e := by
  dsimp only
  let i := Fin.ofNat 8 (4*g.val+e.val/4)
  let j := Fin.ofNat 8 (4*(other g).val+e.val%4)
  have he : vec (offBlock (mappedReduced f b p l m 0 s) g) e=
      f (coefficientPoly (movingReduced b p l m 0 s i j)) := by
    fin_cases g <;> fin_cases e <;> rfl
  rw [he,mapped_coefficient_five f _ (hDegree s i j)]
  unfold evalEntries
  apply Finset.sum_congr rfl
  intro k _
  rw [firstPacked,pack_column]
  rfl

end Ring

/-- The actual 48 interior templates hold as weighted polynomial
divisibility, not just at the graph rank witness. -/
theorem first_interior_weighted_divisibility
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hDegree : ∀ s i j,
      let n := movingReduced b (rulingRatio b) l m 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (g : Fin 2) (i : Fin 48) :
    polyCubic (movingData b (rulingRatio b) l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (firstPacked b (rulingRatio b) l m g j)*
        WeightedCrossRank.weightedRow (movingData b (rulingRatio b) l m)
          g ⟨i.val,by omega⟩ j := by
  let p := rulingRatio b
  let a0 := movingData b p l m
  let f := Ideal.Quotient.mk (movingIdeal b p l m)
  let a := (a0.map (MvPolynomial.C : DualNumber K →+* JP K)).map f
  let c := f (MvPolynomial.X 0)
  let d := f (MvPolynomial.X 1)
  let s := sample a g c d
  let w := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
  let V : Fin 160 → MovingQuotient b p l m :=
    fun j => f (MvPolynomial.C (firstPacked b p l m g j))
  let ii : Fin 96 := ⟨i.val,by have hi := i.isLt; omega⟩
  have hI := quotient_actual_interior o hR hO hs hp 0 g
  have he (ch : Fin 2) : evalEntries s V ch=
      vec (offBlock (mappedReduced f b p l m 0 ch) g) :=
    funext (fun e => mapped_first_entry f b p l m g ch e hDegree)
  have hS : s.q • evalEntries s V 0+s.K.mulVec (evalEntries s V 1)=0 := by
    rw [he 0,he 1]
    exact hI.1
  have hL : w • s.P.mulVec (evalEntries s V 0)=0 := by
    rw [he 0]
    exact hI.2.1
  have hM : w • s.Q.mulVec (evalEntries s V 1)=0 := by
    rw [he 1]
    exact hI.2.2
  have hz := weighted_point_row s V w hS hL hM i
  have hrow (j : Fin 160) :
      f (polyRow a0 g ii j)=CrossCoefficient.pointRow s i j := by
    rw [polyRow,row_map]
    change row a g c d ii j=_
    rw [row,if_pos i.isLt]
    congr 1
    apply Fin.ext
    simp [ii,Fin.val_ofNat,Nat.mod_eq_of_lt i.isLt]
  have hw : f (WeightedCrossRank.polyWeight a0)=w := by
    change f (WeightedCrossProjector.commonWeight
      (q (a0.map MvPolynomial.C).left (MvPolynomial.X 0))
      (q (a0.map MvPolynomial.C).right (MvPolynomial.X 1)))=_
    simp only [WeightedCrossProjector.commonWeight,map_mul,map_pow,map_q]
    rfl
  have hweighted (j : Fin 160) :
      f (WeightedCrossRank.weightedRow a0 g ii j)=
        w*CrossCoefficient.pointRow s i j := by
    rw [WeightedCrossRank.weightedRow,map_mul,hw,hrow]
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f (∑ j : Fin 160,MvPolynomial.C (firstPacked b p l m g j)*
    WeightedCrossRank.weightedRow a0 g ii j)=0
  simp only [map_sum,map_mul,hweighted]
  change (∑ j : Fin 160,V j*(w*CrossCoefficient.pointRow s i j))=0
  calc
    _ = w*(∑ j : Fin 160,CrossCoefficient.pointRow s i j*V j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = 0 := hz

/-- Product-rule transfer for the weighted operator itself.
The derivative of the scalar weight, the spectral matrix, the
monomials, and the moving cubic quotient all disappear for the
proved reason: the full constant coefficient vector is zero. -/
theorem first_weighted_derivative_divisibility (b : GraphBase K) (p l m : K)
    (g : Fin 2) (i : Fin 96)
    (hC : polyCubic (physicalData b l m)≠0)
    (h0 : ∀ j,(firstPacked b p l m g j).fst=0)
    (h : polyCubic (movingData b p l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (firstPacked b p l m g j)*
        WeightedCrossRank.weightedRow (movingData b p l m) g i j) :
    polyCubic (physicalData b l m) ∣
      ∑ j : Fin 160,actualDerivativeVector b p l m 0 g j •
        WeightedCrossRank.weightedRow (physicalData b l m) g i j := by
  have hrow (j : Fin 160) :
      (polynomialJetAt (K:=K)).value
        (WeightedCrossRank.weightedRow (movingData b p l m) g i j)=
        WeightedCrossRank.weightedRow (physicalData b l m) g i j := by
    rw [polynomial_value_eq,Agent27RankCoefficient.map_weighted_row,movingData_fst]
  have e := jet_divisibility_constant_zero (polynomialJetAt (K:=K))
    (polyCubic (movingData b p l m))
    (WeightedCrossRank.weightedRow (movingData b p l m) g i)
    (fun j => MvPolynomial.C (firstPacked b p l m g j)) h
    (by rwa [moving_cubic_value])
    (fun j => by rw [polyJet_value_C,h0 j,map_zero])
  simpa only [moving_cubic_value,hrow,polyJet_tangent_C,
    firstPacked_snd,MvPolynomial.smul_eq_C_mul] using e

/-- An unweighted boundary row already proved over the base field
may be multiplied by the common weight. This does not cancel it. -/
theorem weight_boundary (a : Data K) (g : Fin 2)
    (i : Fin 96) (v : Fin 160 → K)
    (h : polyCubic a ∣ ∑ j : Fin 160,v j • polyRow a g i j) :
    polyCubic a ∣ ∑ j : Fin 160,v j • WeightedCrossRank.weightedRow a g i j := by
  have he : (∑ j : Fin 160,v j • WeightedCrossRank.weightedRow a g i j)=
      WeightedCrossRank.polyWeight a*(∑ j : Fin 160,v j • polyRow a g i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [WeightedCrossRank.weightedRow,MvPolynomial.smul_eq_C_mul]
    ring
  rw [he,mul_comm]
  exact dvd_mul_of_dvd_left h _

end
end Brent.Paper2.Nonlinear.Receiving.Agent104DerivativeClosure
