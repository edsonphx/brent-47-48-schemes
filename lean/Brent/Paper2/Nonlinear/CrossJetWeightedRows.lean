import Brent.Paper2.Nonlinear.DerivativeClosureRows

/-! The original weighted derivative equations for either physical odd
slice. The proof retains the complete moving coefficient vector, common
spectral weight, and moving cubic before taking its first derivative. -/
namespace Brent.Paper2.Nonlinear.Receiving.CrossJetWeightedRows
open PhysicalSource FirstJetPath CrossBoundary
open JetSpectral (movingData movingData_fst)
open SingleAxisJet DerivativeClosure
open GraphConstant (crossConstant crossConstant_binding)
open OddInterior (polynomialJetAt polyJet_value_C polyJet_tangent_C
  jet_divisibility_constant_zero)
open CrossPolynomialOperator CrossProjectorBinding
open ActualGenericCrossRows (evalEntries)
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The original 160-column coefficient vector for either physical odd slice. -/
def packedCross (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Fin 160 → DualNumber K :=
  packBoundary (fun s k e => fiveDual (movingReduced b p l m h s
    (Fin.ofNat 8 (4*g.val+e.val/4))
    (Fin.ofNat 8 (4*(other g).val+e.val%4))) k)

theorem packedCross_fst (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (j : Fin 160) :
    (packedCross b p l m h g j).fst=crossConstant b p l m h g j := by
  unfold packedCross crossConstant packBoundary
  rcases columnsEquiv.symm j with ⟨s,k,e⟩
  exact fiveDual_fst _ k

theorem packedCross_snd (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (j : Fin 160) :
    (packedCross b p l m h g j).snd=actualDerivativeVector b p l m h g j := by
  unfold packedCross actualDerivativeVector packBoundary derivativeEntries
  rcases columnsEquiv.symm j with ⟨s,k,e⟩
  exact fiveDual_snd _ k

theorem packedCross_constant_zero (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (hQ : (Q b).det≠0)
    (h0 : ActualGenericCrossRows.actualVector b (FirstJetPath.diagonalInput b)
      l m h g=0) (j : Fin 160) :
    (packedCross b p l m h g j).fst=0 := by
  rw [packedCross_fst,crossConstant_binding b p l m h g hQ,h0]
  rfl

section Ring
variable {T : Type*} [CommRing T]

/-- Each quotient evaluation is exactly the corresponding entry
of the physical selected-slice coefficient vector. -/
theorem mapped_entry (f : JP K →+* T) (b : GraphBase K)
    (p l m : K) (h g s : Fin 2) (e : Fin 16)
    (hDegree : ∀ s i j,
      let n := movingReduced b p l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0) :
    let a := ((movingData b p l m).map
      (MvPolynomial.C : DualNumber K →+* JP K)).map f
    let c := f (MvPolynomial.X 0)
    let d := f (MvPolynomial.X 1)
    evalEntries (sample a g c d)
      (fun j => f (MvPolynomial.C (packedCross b p l m h g j))) s e=
      vec (offBlock (mappedReduced f b p l m h s) g) e := by
  dsimp only
  let i := Fin.ofNat 8 (4*g.val+e.val/4)
  let j := Fin.ofNat 8 (4*(other g).val+e.val%4)
  have he : vec (offBlock (mappedReduced f b p l m h s) g) e=
      f (coefficientPoly (movingReduced b p l m h s i j)) := by
    fin_cases g <;> fin_cases e <;> rfl
  rw [he,mapped_coefficient_five f _ (hDegree s i j)]
  unfold evalEntries
  apply Finset.sum_congr rfl
  intro k _
  rw [packedCross,pack_column]
  rfl

end Ring

/-- The actual 48 interior templates hold as weighted polynomial
divisibility, not just at the graph rank witness. -/
theorem interior_weighted_divisibility
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) (h : Fin 2)
    (hDegree : ∀ s i j,
      let n := movingReduced b (rulingRatio b) l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (g : Fin 2) (i : Fin 48) :
    polyCubic (movingData b (rulingRatio b) l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (packedCross b (rulingRatio b) l m h g j)*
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
    fun j => f (MvPolynomial.C (packedCross b p l m h g j))
  let ii : Fin 96 := ⟨i.val,by have hi := i.isLt; omega⟩
  have hI := quotient_actual_interior o hR hO hs hp h g
  have he (ch : Fin 2) : evalEntries s V ch=
      vec (offBlock (mappedReduced f b p l m h ch) g) :=
    funext (fun e => mapped_entry f b p l m h g ch e hDegree)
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
  change f (∑ j : Fin 160,MvPolynomial.C (packedCross b p l m h g j)*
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
theorem weighted_derivative_divisibility (b : GraphBase K) (p l m : K)
    (h g : Fin 2) (i : Fin 96)
    (hC : polyCubic (physicalData b l m)≠0)
    (h0 : ∀ j,(packedCross b p l m h g j).fst=0)
    (hdiv : polyCubic (movingData b p l m) ∣
      ∑ j : Fin 160,MvPolynomial.C (packedCross b p l m h g j)*
        WeightedCrossRank.weightedRow (movingData b p l m) g i j) :
    polyCubic (physicalData b l m) ∣
      ∑ j : Fin 160,actualDerivativeVector b p l m h g j •
        WeightedCrossRank.weightedRow (physicalData b l m) g i j := by
  have hrow (j : Fin 160) :
      (polynomialJetAt (K:=K)).value
        (WeightedCrossRank.weightedRow (movingData b p l m) g i j)=
        WeightedCrossRank.weightedRow (physicalData b l m) g i j := by
    rw [polynomial_value_eq,RankCoefficient.map_weighted_row,movingData_fst]
  have e := jet_divisibility_constant_zero (polynomialJetAt (K:=K))
    (polyCubic (movingData b p l m))
    (WeightedCrossRank.weightedRow (movingData b p l m) g i)
    (fun j => MvPolynomial.C (packedCross b p l m h g j)) hdiv
    (by rwa [moving_cubic_value])
    (fun j => by rw [polyJet_value_C,h0 j,map_zero])
  simpa only [moving_cubic_value,hrow,polyJet_tangent_C,
    packedCross_snd,MvPolynomial.smul_eq_C_mul] using e

end
end Brent.Paper2.Nonlinear.Receiving.CrossJetWeightedRows
