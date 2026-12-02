import Brent.Paper2.Nonlinear.Agent59JetSpectralWeighted

/-! Differentiation of the actual interior operator. Constant-vector
vanishing is an explicit input, not inferred from the differentiated
equations. No differentiation of a matrix inverse is omitted. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent59JetSpectral
open PhysicalSource Agent26CrossBoundary CrossPolynomialOperator
open CrossProjectorBinding
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def sndAdd : DualNumber K →+ K where
  toFun z := z.snd
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Full square-zero product rule. In particular, the moving matrix
contributes its derivative against the constant vector. No field or
cancellation property of the dual-number algebra is used. -/
theorem snd_mulVec_productRule
    (A : Matrix (Fin 16) (Fin 16) (DualNumber K))
    (v : Fin 16 → DualNumber K) :
    (fun i => (A.mulVec v i).snd)=
      (A.map jetFst).mulVec (fun i => (v i).snd)+
      (A.map (fun z => z.snd)).mulVec (fun i => (v i).fst) := by
  funext i
  change sndAdd (∑ j, A i j*v j)=
    (∑ j, (A i j).fst*(v j).snd)+(∑ j, (A i j).snd*(v j).fst)
  rw [map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [DualNumber.snd_mul,smul_eq_mul,mul_comm]

theorem snd_mulVec_zeroBase (A : Matrix (Fin 16) (Fin 16) (DualNumber K))
    (v : Fin 16 → DualNumber K) (hv : ∀ i, (v i).fst=0) :
    (fun i => (A.mulVec v i).snd)=
      (A.map jetFst).mulVec (fun i => (v i).snd) := by
  rw [snd_mulVec_productRule]
  have hz : (A.map (fun z => z.snd)).mulVec (fun i => (v i).fst)=0 := by
    funext i
    change (∑ j, (A i j).snd*(v j).fst)=0
    simp [hv]
  rw [hz,add_zero]

theorem fst_mulVec_zeroBase (A : Matrix (Fin 16) (Fin 16) (DualNumber K))
    (v : Fin 16 → DualNumber K) (hv : ∀ i, (v i).fst=0) :
    ∀ i, (A.mulVec v i).fst=0 := by
  intro i
  change jetFst (∑ j,A i j*v j)=0
  rw [map_sum]
  simp [map_mul,hv]

theorem snd_swap_zeroBase (s : CrossCoefficient.Sample (DualNumber K))
    (v w : Fin 16 → DualNumber K)
    (hv : ∀ i, (v i).fst=0) (hw : ∀ i, (w i).fst=0)
    (h : s.q • v+s.K.mulVec w=0) :
    (CrossCoefficient.mapSample jetFst s).q • (fun i => (v i).snd)+
      (CrossCoefficient.mapSample jetFst s).K.mulVec
        (fun i => (w i).snd)=0 := by
  funext i
  have he := congrArg (fun z : Fin 16 → DualNumber K => (z i).snd) h
  change (s.q*v i).snd+(s.K.mulVec w i).snd=0 at he
  have hm := congrFun (snd_mulVec_zeroBase s.K w hw) i
  rw [hm] at he
  simpa [CrossCoefficient.mapSample,DualNumber.snd_mul,smul_eq_mul,hv i,mul_comm] using he

theorem snd_weighted_zeroBase
    (A : Matrix (Fin 16) (Fin 16) (DualNumber K))
    (z : DualNumber K) (v : Fin 16 → DualNumber K)
    (hv : ∀ i, (v i).fst=0) (h : z • A.mulVec v=0) :
    jetFst z • (A.map jetFst).mulVec (fun i => (v i).snd)=0 := by
  funext i
  have he := congrArg (fun w : Fin 16 → DualNumber K => (w i).snd) h
  change (z*(A.mulVec v i)).snd=0 at he
  have hm := congrFun (snd_mulVec_zeroBase A v hv) i
  have hz := fst_mulVec_zeroBase A v hv i
  simpa [DualNumber.snd_mul,smul_eq_mul,hz,hm,mul_comm] using he

/-- The three interior blocks after differentiation. All matrices
are the actual constant physical sample, not a newly selected
operator. The input identities can be supplied by actual_swap_rows
and actual_weighted_spectral_of_pair. -/
theorem actual_interior_derivative
    (b : GraphBase K) (p l m : K) (h g : Fin 2)
    (c d : DualNumber K)
    (v0 : ∀ i, (vec (offBlock (reducedMatrix b p l m h 0 c d) g) i).fst=0)
    (v1 : ∀ i, (vec (offBlock (reducedMatrix b p l m h 1 c d) g) i).fst=0)
    (swap : let s := sample (movingData b p l m) g c d
      s.q • vec (offBlock (reducedMatrix b p l m h 0 c d) g)+
      s.K.mulVec (vec (offBlock (reducedMatrix b p l m h 1 c d) g))=0)
    (spectral : let a := movingData b p l m
      let s := sample a g c d
      let z := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
      z • s.P.mulVec (vec (offBlock (reducedMatrix b p l m h 0 c d) g))=0 ∧
      z • s.Q.mulVec (vec (offBlock (reducedMatrix b p l m h 1 c d) g))=0) :
    let a := physicalData b l m
    let s := sample a g c.fst d.fst
    let z := WeightedCrossProjector.commonWeight (q a.left c.fst) (q a.right d.fst)
    let v := fun i => (vec (offBlock (reducedMatrix b p l m h 0 c d) g) i).snd
    let w := fun i => (vec (offBlock (reducedMatrix b p l m h 1 c d) g) i).snd
    s.q • v+s.K.mulVec w=0 ∧ z • s.P.mulVec v=0 ∧ z • s.Q.mulVec w=0 := by
  dsimp only at swap spectral ⊢
  let a := movingData b p l m
  let s := sample a g c d
  let v := vec (offBlock (reducedMatrix b p l m h 0 c d) g)
  let w := vec (offBlock (reducedMatrix b p l m h 1 c d) g)
  let z := WeightedCrossProjector.commonWeight (q a.left c) (q a.right d)
  have hs : CrossCoefficient.mapSample jetFst s=
      sample (physicalData b l m) g c.fst d.fst := by
    dsimp only [s,a]
    rw [sample_map,movingData_fst]
    rfl
  have hz : jetFst z=WeightedCrossProjector.commonWeight
      (q (physicalData b l m).left c.fst) (q (physicalData b l m).right d.fst) := by
    dsimp only [z,WeightedCrossProjector.commonWeight]
    simp only [map_mul,map_pow,map_q]
    have ha := movingData_fst b p l m
    have hl := congrArg Data.left ha
    have hm := congrArg Data.right ha
    change a.left.map jetFst=(physicalData b l m).left at hl
    change a.right.map jetFst=(physicalData b l m).right at hm
    rw [hl,hm]
    rfl
  have hswap := snd_swap_zeroBase s v w v0 v1 swap
  have hP := snd_weighted_zeroBase s.P z v v0 spectral.1
  have hQ := snd_weighted_zeroBase s.Q z w v1 spectral.2
  -- Project the sample equality at P and Q.
  have hp := congrArg CrossCoefficient.Sample.P hs
  have hq := congrArg CrossCoefficient.Sample.Q hs
  change s.P.map jetFst=_ at hp
  change s.Q.map jetFst=_ at hq
  rw [hs] at hswap
  rw [hz,hp] at hP
  rw [hz,hq] at hQ
  exact ⟨hswap,hP,hQ⟩

end
end Brent.Paper2.Nonlinear.Receiving.Agent59JetSpectral
