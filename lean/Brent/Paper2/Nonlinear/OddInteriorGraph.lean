import Brent.Paper2.Nonlinear.OddInteriorJet
import Brent.Paper2.Nonlinear.OddJetCoefficients

/-! development contributor: connect the physical moving-root jet of development contributor to the
same 448-column interior operator. No independent derivative
unknowns or change of the cubic pivot are introduced. -/
namespace Brent.Paper2.Nonlinear.Receiving.OddInterior
open scoped BigOperators
open PhysicalSource
open CrossPolynomialOperator (block H J q)
open CrossProjectorBinding (Even8 vec)
open OddJetCoefficients
noncomputable section

section Ring
variable {R A : Type*} [CommRing R] [CommRing A]

def Odd8 (B : B8 (A:=R)) : Prop :=
  ∀ i j : Fin 8,i.val/4=j.val/4 → B i j=0

theorem odd8_mul_even {B J : B8 (A:=R)} (hB : Odd8 B) (hJ : Even8 J) :
    Odd8 (B*J) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : i.val/4=k.val/4
  · rw [hB i k h,zero_mul]
  · rw [hJ k j (by intro e; exact h (hij.trans e.symm)),mul_zero]

theorem odd8_mul_odd {B C : B8 (A:=R)} (hB : Odd8 B) (hC : Odd8 C) :
    Even8 (B*C) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : i.val/4=k.val/4
  · rw [hB i k h,zero_mul]
  · have hk : k.val/4=j.val/4 := by
      have hi := i.isLt
      have hj := j.isLt
      have hk := k.isLt
      omega
    rw [hC k j hk,mul_zero]

theorem even8_map (f : R →+* A) {B : B8 (A:=R)} (h : Even8 B) :
    Even8 (B.map f) := by
  intro i j hij
  simp [Matrix.map_apply,h i j hij]

theorem affine_even (f : R →+* A) (B : Fin 3 → B8 (A:=R))
    (h : ∀ k,Even8 (B k)) (c d : A) :
    Even8 ((B 0).map f+c • (B 1).map f+d • (B 2).map f) := by
  intro i j hij
  simp [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,h _ i j hij]

def jetAffine (f : R →+* A) (B : Fin 3 → B8 (A:=R)) (c d : A) : B8 (A:=A) :=
  (B 0).map f+c • (B 1).map f+d • (B 2).map f

/-- The nine physical numerator coefficients commute with arbitrary
base change, including passage to a cubic quotient of a jet ring. -/
theorem commRing_map (f : R →+* A) (B J C : Fin 3 → B8 (A:=R))
    (i j : Fin 8) :
    commRing (fun k => (B k).map f) (fun k => (J k).map f)
      (fun k => (C k).map f) i j=
      CubicReduction.mapCoeff f (commRing B J C i j) := by
  simp [commRing,OddJetCoefficients.diff,tripleRing,CubicReduction.mapCoeff,
    ← Matrix.map_mul,Matrix.map_apply]

theorem jet_comm_expand (f : R →+* A) (B J C : Fin 3 → B8 (A:=R))
    (c d : A) (h0 : B 0*J 0*C 0=C 0*J 0*B 0) (i j : Fin 8) :
    (CommutatorIdentities.odd (jetAffine f B c d) (jetAffine f C c d)
      (jetAffine f J c d)) i j=
      CubicReduction.eval (CubicReduction.mapCoeff f (commRing B J C i j)) c d := by
  have h := comm_expand (fun k => (B k).map f) (fun k => (J k).map f)
    (fun k => (C k).map f) c d i j
  change (CommutatorIdentities.odd (jetAffine f B c d) (jetAffine f C c d)
    (jetAffine f J c d)) i j=_ at h
  rw [commRing_map,← Matrix.map_mul,← Matrix.map_mul,← Matrix.map_mul,
    ← Matrix.map_mul,h0,sub_self,Matrix.zero_apply,zero_add] at h
  exact h

/-- A reduction with any explicitly supplied pivot reciprocal
preserves even support. No field structure is used. -/
theorem jet_reduced_even (B J C : Fin 3 → B8 (A:=R))
    (hB : ∀ k,Odd8 (B k)) (hJ : ∀ k,Even8 (J k))
    (hC : ∀ k,Odd8 (C k)) (Q : CubicReduction.Coeff R)
    (r : R) (ch : Nat) (k : Fin 7) (i j : Fin 8)
    (hij : i.val/4≠j.val/4) :
    CubicReduction.vector
      (CubicReduction.subtractMultiple (commRing B J C i j) Q
        ((commRing B J C i j).ccd*r)) ch k=0 := by
  have hBC (a b c : Fin 3) : (B a*J b*C c) i j=0 :=
    (odd8_mul_odd (odd8_mul_even (hB a) (hJ b)) (hC c)) i j hij
  have hCB (a b c : Fin 3) : (C a*J b*B c) i j=0 :=
    (odd8_mul_odd (odd8_mul_even (hC a) (hJ b)) (hB c)) i j hij
  fin_cases k <;> simp [CubicReduction.vector,CubicReduction.subtractMultiple,
    commRing,OddJetCoefficients.diff,tripleRing,hBC,hCB]

/-- Ring-generic bridge from the two physical remainder evaluations
to all 104 exact archived rows. -/
theorem rows_of_evaluations (Hl Hm Jl Jm N2 N3 : B8 (A:=A)) (qm c d : A)
    (B : Fin 2 → Fin 7 → B8 (A:=A))
    (hHm : Even8 Hm) (hHl : Even8 Hl) (hJl : Even8 Jl) (hJm : Even8 Jm)
    (hInv : Hm*Jm=qm • (1 : B8 (A:=A)))
    (h2 : CommutatorIdentities.cross Hm Jl N2=0)
    (h3 : CommutatorIdentities.cross Hm Jl N3=0)
    (hs2 : CommutatorIdentities.cross Hl Jm N2=0)
    (hs3 : CommutatorIdentities.cross Hl Jm N3=0)
    (hB : ∀ ch k,Even8 (B ch k))
    (hL : evalSeven (interiorSample Hl Hm Jl Jm qm c d) B 0=
      CommutatorIdentities.odd N2 N3 Jl)
    (hM : evalSeven (interiorSample Hl Hm Jl Jm qm c d) B 1=
      CommutatorIdentities.odd N2 N3 Jm) :
    (pointMatrix (interiorSample Hl Hm Jl Jm qm c d)).mulVec (pack B)=0 := by
  let s := interiorSample Hl Hm Jl Jm qm c d
  have hrows := interior_identities Hl Hm Jl Jm N2 N3 qm
    hHm hHl hJl hJm hInv h2 h3 hs2 hs3
  have he (ch : Fin 2) := eval_pack_even s B hB ch
  apply all_point_rows s B
  · intro g
    rw [hL,hM]
    exact (hrows.1 g).1
  · intro g
    rw [hL]
    exact (hrows.1 g).2.1
  · intro g
    rw [hM]
    exact (hrows.1 g).2.2
  · intro ch i
    fin_cases ch
    · change (∑ g : Fin 2,∑ e : Fin 16,
        vec (block (Jl*(Hm*Jl)^i.val).transpose g) e*
          vec (block (evalSeven s B 0) g) e)=0
      rw [← trace_blocks _ _ (he 0),hL]
      exact (hrows.2 i).1
    · change (∑ g : Fin 2,∑ e : Fin 16,
        vec (block (Jm*(Hl*Jm)^i.val).transpose g) e*
          vec (block (evalSeven s B 1) g) e)=0
      rw [← trace_blocks _ _ (he 1),hM]
      exact (hrows.2 i).2

end Ring

section Graph
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def graphCoefficients (b : GraphBase K) (p l m : K) :
    Fin 2 → Fin 7 → B8 (A:=DualNumber K) :=
  fun ch k i j => CubicReduction.vector (actualReduced b p l m ch i j) ch.val k

def graphPacked (b : GraphBase K) (p l m : K) : Fin 448 → DualNumber K :=
  pack (graphCoefficients b p l m)

theorem graph_physIndex (g : Fin 2) (i : Fin 4) :
    Fin.ofNat 8 (4*g.val+i.val)=physIndex g i := by
  apply Fin.ext
  have hg := g.isLt
  have hi := i.isLt
  simp [physIndex,Fin.val_ofNat,Nat.mod_eq_of_lt (show 4*g.val+i.val<8 by omega)]

theorem graphPacked_entry (b : GraphBase K) (p l m : K) (j : Fin 448) :
    graphPacked b p l m j=
      coefficientEntry b p l m (grade j) (chartIndex j) (monIndex j)
        (Fin.ofNat 4 (j.val/4)) (Fin.ofNat 4 j.val) := by
  have hr : Fin.ofNat 4 ((entry j).val/4)=Fin.ofNat 4 (j.val/4) := by
    apply Fin.ext
    change ((j.val%16)/4)%4=(j.val/4)%4
    omega
  have hc : Fin.ofNat 4 (entry j).val=Fin.ofNat 4 j.val := by
    apply Fin.ext
    change (j.val%16)%4=j.val%4
    omega
  simp only [graphPacked,pack,vec,block,hr,hc,graph_physIndex,
    graphCoefficients,coefficientEntry]

/-- The derivative vector here is definitionally the development contributor
physical coefficient derivative, with all 448 positions matched. -/
theorem graphPacked_snd (b : GraphBase K) (p l m : K) :
    (fun j => (graphPacked b p l m j).snd)=derivativeVector b p l m := by
  funext j
  rw [graphPacked_entry]
  rfl

def dualJetAt : JetAt (DualNumber K) K where
  value := {
    toFun := fun a => a.fst
    map_one' := rfl
    map_mul' := by intro a b; exact TrivSqZeroExt.fst_mul a b
    map_zero' := rfl
    map_add' := by intro a b; rfl }
  tangent := {
    toFun := fun a => a.snd
    map_zero' := rfl
    map_add' := by intro a b; rfl }
  product := by intro a b; simp [DualNumber.snd_mul,smul_eq_mul,mul_comm,add_comm]

theorem graph_actual_reduced_support (b : GraphBase K) (p l m : K)
    (hp : (cubicJet b p l m).ccd.fst≠0)
    (hl : (cubicJet b p l m).ccc=0) (hm : (cubicJet b p l m).ddd=0)
    (i j : Fin 8) :
    (actualReduced b p l m 0 i j).ccd=0 ∧
      (actualReduced b p l m 0 i j).ddd=0 ∧
      (actualReduced b p l m 1 i j).ccd=0 ∧
      (actualReduced b p l m 1 i j).ccc=0 :=
  ⟨reduced_pivot_zero _ _ hp,
    reduced_pure_left _ _ (oddCoeff_left_pure b p l m i j) hm,
    reduced_pivot_zero _ _ hp,
    reduced_pure_right _ _ (oddCoeff_right_pure b p l m i j) hl⟩

theorem graph_coeff_even (b : GraphBase K) (p l m : K)
    (hN : ∀ h k,Odd8 (physicalOddAffine b p l m h k))
    (hJ : ∀ ch k,Even8 (inverseAffineJet b p l m ch k))
    (ch : Fin 2) (k : Fin 7) :
    Even8 (graphCoefficients b p l m ch k) := by
  intro i j hij
  exact jet_reduced_even _ _ _ (hN 0) (hJ ch) (hN 1)
    (cubicJet b p l m) (pivotInv (cubicJet b p l m)) ch.val k i j hij

theorem graph_coeff_zero (b : GraphBase K) (p l m : K)
    (hN : ∀ h k,Odd8 (physicalOddAffine b p l m h k))
    (hJ : ∀ ch k,Even8 (inverseAffineJet b p l m ch k))
    (hz : graphPacked b p l m=0) : graphCoefficients b p l m=0 :=
  pack_injective_even _ (graph_coeff_even b p l m hN hJ) hz


/-- The derivative of each of the fourteen full coefficient matrices
vanishes when the 448-column derivative vanishes. This does not
require the constant packed vector to vanish. Off-block entries are
zero by physical parity, not by a rank or specialization argument. -/
theorem graph_coeff_snd_zero (b : GraphBase K) (p l m : K)
    (hN : ∀ h k,Odd8 (physicalOddAffine b p l m h k))
    (hJ : ∀ ch k,Even8 (inverseAffineJet b p l m ch k))
    (hz : derivativeVector b p l m=0) :
    ∀ ch k i j, (graphCoefficients b p l m ch k i j).snd=0 := by
  let B : Fin 2 → Fin 7 → B8 (A:=K) :=
    fun ch k i j => (graphCoefficients b p l m ch k i j).snd
  have hB : ∀ ch k,Even8 (B ch k) := by
    intro ch k i j hij
    change (graphCoefficients b p l m ch k i j).snd=0
    exact congrArg (fun x : DualNumber K => x.snd)
      (graph_coeff_even b p l m hN hJ ch k i j hij)
  have hpack : pack B=derivativeVector b p l m :=
    calc
      pack B = (fun j => (graphPacked b p l m j).snd) := rfl
      _ = derivativeVector b p l m := graphPacked_snd b p l m
  have hzero : B=0 := pack_injective_even B hB (hpack.trans hz)
  intro ch k i j
  exact congrArg (fun C : Fin 2 → Fin 7 → B8 (A:=K) => C ch k i j) hzero

/-- Independent constant and tangent vanishing suffice for full
dual-number vanishing; no assumption of a field of dual numbers. -/
theorem graph_coeff_zero_of_jets (b : GraphBase K) (p l m : K)
    (hN : ∀ h k,Odd8 (physicalOddAffine b p l m h k))
    (hJ : ∀ ch k,Even8 (inverseAffineJet b p l m ch k))
    (h0 : (fun j => (graphPacked b p l m j).fst)=0)
    (h1 : derivativeVector b p l m=0) :
    graphCoefficients b p l m=0 := by
  apply graph_coeff_zero b p l m hN hJ
  have ht : (fun j => (graphPacked b p l m j).snd)=0 :=
    (graphPacked_snd b p l m).trans h1
  funext j
  apply TrivSqZeroExt.ext
  · exact congrFun h0 j
  · exact congrFun ht j


/-- First-jet row equation with the operator derivative retained.
This theorem uses the actual development contributor vector, not a fresh vector. -/
theorem physical_graph_jet_full (b : GraphBase K) (p l m : K)
    (s : OddJetCoefficient.Sample (DualNumber K))
    (h : (pointMatrix s).mulVec (graphPacked b p l m)=0) :
    (pointMatrix (OddJetCoefficient.mapSample (dualJetAt (K:=K)).value s)).mulVec
      (derivativeVector b p l m)+
      (tangentMatrix (dualJetAt (K:=K)) (pointMatrix s)).mulVec
        (fun j => (graphPacked b p l m j).fst)=0 := by
  have e := graph_point_jet_full (dualJetAt (K:=K)) s (graphPacked b p l m) h
  change (pointMatrix (OddJetCoefficient.mapSample (dualJetAt (K:=K)).value s)).mulVec
    (fun j => (graphPacked b p l m j).snd)+
      (tangentMatrix (dualJetAt (K:=K)) (pointMatrix s)).mulVec
        (fun j => (graphPacked b p l m j).fst)=0 at e
  rwa [graphPacked_snd] at e

theorem physical_graph_jet (b : GraphBase K) (p l m : K)
    (s : OddJetCoefficient.Sample (DualNumber K))
    (h : (pointMatrix s).mulVec (graphPacked b p l m)=0)
    (h0 : (fun j => (graphPacked b p l m j).fst)=0) :
    (pointMatrix (OddJetCoefficient.mapSample (dualJetAt (K:=K)).value s)).mulVec
      (derivativeVector b p l m)=0 := by
  simpa [h0,Matrix.mulVec_zero] using physical_graph_jet_full b p l m s h

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.OddInterior
