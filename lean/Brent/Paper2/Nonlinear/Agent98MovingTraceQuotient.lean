import Brent.Paper2.Nonlinear.Agent79JetProjectorMoving
import Brent.Paper2.Nonlinear.Agent71SingleAxisJetPolynomialLift

/-! Ring-valued extension of the actual moving spectral identities.
The physical pair is constructed in the moving cubic coordinate ring
itself, so the subsequent rank argument need not lift sampled points
to the moving cubic or assume its coordinate ring is a field. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent98MovingTraceQuotient
open PhysicalSource Agent26CrossBoundary Agent59JetSpectral
open CrossPolynomialOperator CrossProjectorBinding
open Agent25SpectralTrace (traceGap)
open Agent71SingleAxisJet (JP dual_poly_ext constantDual)
open PhysicalReference (refR rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Exact polynomial extension of the reference identities. Every
evaluation uses the full dual number, not its constant projection. -/
theorem reference_free (a : Ref (DualNumber K)) (t : Fin 2)
    (h : ∀ z : DualNumber K,
      Even8 (H a z) ∧ Even8 (J a z) ∧
      H a z*J a z=q a z • (1 : Jet8 K) ∧
      J a z*H a z=q a z • (1 : Jet8 K) ∧ ringBalanced (H a z)) :
    let b := a.map (MvPolynomial.C : DualNumber K →+* JP K)
    let z := MvPolynomial.X t
    Even8 (H b z) ∧ Even8 (J b z) ∧
      H b z*J b z=q b z • (1 : CrossPolynomialOperator.M (JP K) 8) ∧
      J b z*H b z=q b z • (1 : CrossPolynomialOperator.M (JP K) 8) ∧
      ringBalanced (H b z) := by
  dsimp only
  let b := a.map (MvPolynomial.C : DualNumber K →+* JP K)
  let z : JP K := MvPolynomial.X t
  let A := H b z
  let B := J b z
  let Q := q b z
  let ev (v : Fin 2 → K) : JP K →+* DualNumber K :=
    MvPolynomial.eval (fun i => constantDual (v i))
  have heA (v : Fin 2 → K) : A.map (ev v)=H a (constantDual (v t)) := by
    ext i j
    simp [A,b,z,ev,H,Ref.map,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
  have heB (v : Fin 2 → K) : B.map (ev v)=J a (constantDual (v t)) := by
    ext i j
    simp [B,b,z,ev,J,Ref.map,Matrix.map_apply,Matrix.add_apply,
      Matrix.smul_apply,smul_eq_mul]
  have heQ (v : Fin 2 → K) : ev v Q=q a (constantDual (v t)) := by
    simp [Q,b,z,ev,q,Ref.map]
  change Even8 A ∧ Even8 B ∧ A*B=Q • (1 : CrossPolynomialOperator.M (JP K) 8) ∧
    B*A=Q • (1 : CrossPolynomialOperator.M (JP K) 8) ∧ ringBalanced A
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i j hij
    apply dual_poly_ext
    intro v
    change (A.map (ev v)) i j=ev v 0
    rw [heA,map_zero]
    exact (h _).1 i j hij
  · intro i j hij
    apply dual_poly_ext
    intro v
    change (B.map (ev v)) i j=ev v 0
    rw [heB,map_zero]
    exact (h _).2.1 i j hij
  · ext i j
    apply dual_poly_ext
    intro v
    change ((A*B).map (ev v)) i j=((Q • (1 : CrossPolynomialOperator.M (JP K) 8)).map (ev v)) i j
    rw [Matrix.map_mul,Matrix.map_smul,Matrix.map_one,heA,heB,heQ]
    exact congrFun (congrFun (h _).2.2.1 i) j
  · ext i j
    apply dual_poly_ext
    intro v
    change ((B*A).map (ev v)) i j=((Q • (1 : CrossPolynomialOperator.M (JP K) 8)).map (ev v)) i j
    rw [Matrix.map_mul,Matrix.map_smul,Matrix.map_one,heA,heB,heQ]
    exact congrFun (congrFun (h _).2.2.2.1 i) j
  · unfold ringBalanced
    apply dual_poly_ext
    intro v
    change ev v (block A 0).det=ev v (block A 1).det
    rw [RingHom.map_det,RingHom.map_det,map_block,map_block,heA]
    exact (h _).2.2.2.2

/-- Specialization to a commutative ring, allowing nilpotents and
zero divisors. The polynomial identities were proved before mapping. -/
theorem reference_ring {T : Type*} [CommRing T]
    (f : DualNumber K →+* T) (a : Ref (DualNumber K)) (z : T)
    (h : ∀ c : DualNumber K,
      Even8 (H a c) ∧ Even8 (J a c) ∧
      H a c*J a c=q a c • (1 : Jet8 K) ∧
      J a c*H a c=q a c • (1 : Jet8 K) ∧ ringBalanced (H a c)) :
    Even8 (H (a.map f) z) ∧ Even8 (J (a.map f) z) ∧
      H (a.map f) z*J (a.map f) z=q (a.map f) z • (1 : CrossPolynomialOperator.M T 8) ∧
      J (a.map f) z*H (a.map f) z=q (a.map f) z • (1 : CrossPolynomialOperator.M T 8) ∧
      ringBalanced (H (a.map f) z) := by
  let e : JP K →+* T := MvPolynomial.eval₂Hom f (fun _ => z)
  let b := a.map (MvPolynomial.C : DualNumber K →+* JP K)
  let A := H b (MvPolynomial.X 0)
  let B := J b (MvPolynomial.X 0)
  let Q := q b (MvPolynomial.X 0)
  have heA : A.map e=H (a.map f) z := by
    ext i j
    simp [A,b,e,H,Ref.map,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have heB : B.map e=J (a.map f) z := by
    ext i j
    simp [B,b,e,J,Ref.map,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have heQ : e Q=q (a.map f) z := by simp [Q,b,e,q,Ref.map]
  have hfree := reference_free a 0 h
  change Even8 A ∧ Even8 B ∧ A*B=Q • (1 : CrossPolynomialOperator.M (JP K) 8) ∧
    B*A=Q • (1 : CrossPolynomialOperator.M (JP K) 8) ∧ ringBalanced A at hfree
  obtain ⟨ha,hb,hAB,hBA,hdet⟩ := hfree
  rw [← heA,← heB,← heQ]
  refine ⟨?_,?_,?_,?_,ringBalanced_map e _ hdet⟩
  · intro i j hij
    change e (A i j)=0
    rw [ha i j hij,map_zero]
  · intro i j hij
    change e (B i j)=0
    rw [hb i j hij,map_zero]
  · have k := congrArg (fun M : CrossPolynomialOperator.M (JP K) 8 => M.map e) hAB
    simpa only [Matrix.map_mul,Matrix.map_smul,Matrix.map_one] using k
  · have k := congrArg (fun M : CrossPolynomialOperator.M (JP K) 8 => M.map e) hBA
    simpa only [Matrix.map_mul,Matrix.map_smul,Matrix.map_one] using k

/-- The physical trace identity over independent moving coordinates
extends to any ring receiving the dual-number coefficients. -/
theorem trace_ring {T : Type*} [CommRing T]
    (f : DualNumber K →+* T) (a b : Ref (DualNumber K)) (c d : T)
    (h : ∀ x y : DualNumber K, traceGap (H b y*J a x)=0) :
    traceGap (H (b.map f) d*J (a.map f) c)=0 := by
  let C : DualNumber K →+* JP K := MvPolynomial.C
  let A := H (b.map C) (MvPolynomial.X 1)
  let B := J (a.map C) (MvPolynomial.X 0)
  have hfree : traceGap (A*B)=0 := by
    apply dual_poly_ext
    intro v
    let e : JP K →+* DualNumber K := MvPolynomial.eval (fun i => constantDual (v i))
    have hA : A.map e=H b (constantDual (v 1)) := by
      ext i j
      simp [A,C,e,H,Ref.map,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    have hB : B.map e=J a (constantDual (v 0)) := by
      ext i j
      simp [B,C,e,J,Ref.map,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    change e (traceGap (A*B))=e 0
    rw [← Agent79JetProjector.gap_map_ring,Matrix.map_mul,hA,hB,map_zero]
    exact h _ _
  let e : JP K →+* T := MvPolynomial.eval₂Hom f (![c,d] : Fin 2 → T)
  have hA : A.map e=H (b.map f) d := by
    ext i j
    simp [A,C,e,H,Ref.map,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have hB : B.map e=J (a.map f) c := by
    ext i j
    simp [B,C,e,J,Ref.map,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  have he := congrArg e hfree
  change e (traceGap (A*B))=e 0 at he
  rw [← Agent79JetProjector.gap_map_ring,Matrix.map_mul,hA,hB,map_zero] at he
  exact he

/-- All physical pair hypotheses over an arbitrary receiving ring.
The sole equation on the chart variables is the actual cubic. -/
theorem physical_pair_ring {T : Type*} [CommRing T]
    (f : DualNumber K →+* T)
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (c d : T)
    (hz : cubic ((movingData b (rulingRatio b) l m).map f) c d=0) :
    let a := (movingData b (rulingRatio b) l m).map f
    WeightedCrossProjector.PhysicalPair (H a.left c) (H a.right d)
      (J a.left c) (J a.right d) (q a.left c) (q a.right d) := by
  dsimp only
  let p := rulingRatio b
  let a := movingData b p l m
  let u := o.graph.physical
  have hd := CubicBalance.donorRefUnit b u o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hleft (z : DualNumber K) :
      Even8 (H a.left z) ∧ Even8 (J a.left z) ∧
      H a.left z*J a.left z=q a.left z • (1 : Jet8 K) ∧
      J a.left z*H a.left z=q a.left z • (1 : Jet8 K) ∧
      ringBalanced (H a.left z) := by
    have he := moving_reference_even b u l (rootDot p l m) z hd o.refL o.gramL
    have hi := moving_inverse_pair b u l (rootDot p l m) z hd hc o.r o.refL o.gramL
    have hb := moving_reference_balance b u l (rootDot p l m) z hd hc o.r o.refL o.gramL
    exact ⟨he.1,he.2,hi.1,hi.2,hb⟩
  have hright (z : DualNumber K) :
      Even8 (H a.right z) ∧ Even8 (J a.right z) ∧
      H a.right z*J a.right z=q a.right z • (1 : Jet8 K) ∧
      J a.right z*H a.right z=q a.right z • (1 : Jet8 K) ∧
      ringBalanced (H a.right z) := by
    have he := moving_reference_even b u m (rootDot p m l) z hd o.refR o.gramR
    have hi := moving_inverse_pair b u m (rootDot p m l) z hd hc o.r o.refR o.gramR
    have hb := moving_reference_balance b u m (rootDot p m l) z hd hc o.r o.refR o.gramR
    exact ⟨he.1,he.2,hi.1,hi.2,hb⟩
  obtain ⟨heL,heJ,hLJ,hJL,hdetL⟩ := reference_ring f a.left c hleft
  obtain ⟨heR,heI,hRI,hIR,hdetR⟩ := reference_ring f a.right d hright
  have ht := trace_ring f a.left a.right c d (fun x y =>
    (Agent79JetProjector.moving_trace_pair o hO hs hp x y).1)
  have ht' := trace_ring f a.right a.left d c (fun y x =>
    (Agent79JetProjector.moving_trace_pair o hO hs hp x y).2)
  change WeightedCrossProjector.PhysicalPair
    (H (a.left.map f) c) (H (a.right.map f) d)
    (J (a.left.map f) c) (J (a.right.map f) d)
    (q (a.left.map f) c) (q (a.right.map f) d)
  refine ⟨heL,heR,heJ,heI,hLJ,hJL,hRI,hIR,hdetL,hdetR,?_,sub_eq_zero.mp ht,sub_eq_zero.mp ht'⟩
  let U := H (a.left.map f) c
  let V := H (a.right.map f) d
  change SmallDet.det4 (block (V-U) 0)-SmallDet.det4 (block (V-U) 1)=0 at hz
  rw [SmallDet.det4_eq,SmallDet.det4_eq] at hz
  have e : (block V 0-block U 0).det=(block V 1-block U 1).det :=
    sub_eq_zero.mp hz
  change (block U 0-block V 0).det=(block U 1-block V 1).det
  rw [show block U 0-block V 0= -(block V 0-block U 0) by abel,
    show block U 1-block V 1= -(block V 1-block U 1) by abel,
    Matrix.det_neg,Matrix.det_neg,e]

/-- The actual moving cubic quotient, not a field-valued point
on the cubic. No smoothness or squarefreeness premise is needed. -/
theorem physical_pair_quotient
    {b : GraphBase K} {v : Input K} {l m : K}
    (o : ActualCrossReduction.OpenChart b v l m)
    (hO : (Om b.physical).det≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    let a := movingData b (rulingRatio b) l m
    let I : Ideal (JP K) := Ideal.span {polyCubic a}
    let e := Ideal.Quotient.mk I
    let f := e.comp MvPolynomial.C
    let c := e (MvPolynomial.X 0)
    let d := e (MvPolynomial.X 1)
    let A := a.map f
    WeightedCrossProjector.PhysicalPair (H A.left c) (H A.right d)
      (J A.left c) (J A.right d) (q A.left c) (q A.right d) := by
  dsimp only
  let a := movingData b (rulingRatio b) l m
  let I : Ideal (JP K) := Ideal.span {polyCubic a}
  let e := Ideal.Quotient.mk I
  let f := e.comp MvPolynomial.C
  have hz : cubic (a.map f) (e (MvPolynomial.X 0)) (e (MvPolynomial.X 1))=0 := by
    rw [← map_map_data,← cubic_map]
    change e (polyCubic a)=0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [I]))
  exact physical_pair_ring f o hO hs hp _ _ hz

end
end Brent.Paper2.Nonlinear.Receiving.Agent98MovingTraceQuotient
