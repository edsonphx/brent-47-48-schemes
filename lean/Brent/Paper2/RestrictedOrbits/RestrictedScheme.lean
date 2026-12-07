import Brent.BinaryScheme.Universal
import Brent.EmbeddingDimension
import Brent.Paper2.BinaryOrbit.FiniteTypeImage

/-! Actual ordered restricted Brent schemes, not reduced solution sets.
The fixed coordinates are equations X_x - q_x in the original polynomial
ring. Additional fixed coordinates describe the normalization slice.
The universal property below holds over every commutative coefficient
ring, including rings with nilpotents. -/
namespace Brent.Paper2.RestrictedOrbits
open Brent MvPolynomial
open scoped BigOperators
noncomputable section

abbrev Term := Fin 48
abbrev Vertex := Fin 4
abbrev Entry := Vertex × Vertex
abbrev Var := Variable Vertex Term
abbrev Table (R : Type*) := Decomposition R Vertex Term

variable {K : Type*} [Field K]

def external (S : Finset Term) : Set Var := {x | x.1 ∉ S}

def fixedIdeal (q : Table K) (F : Set Var) : Ideal (MvPolynomial Var K) :=
  brentIdeal K Vertex Term ⊔
    Ideal.span (Set.range fun x : F => X x.val - C (q.coordinates x.val))

abbrev RestrictedRing (q : Table K) (F : Set Var) :=
  MvPolynomial Var K ⧸ fixedIdeal q F

def Fixes {R : Type*} [CommRing R] (f : K →+* R)
    (q : Table K) (F : Set Var) (d : Table R) : Prop :=
  ∀ x ∈ F, d.coordinates x = f (q.coordinates x)

def universal (q : Table K) (F : Set Var) : Table (RestrictedRing q F) :=
  ⟨fun s a => Ideal.Quotient.mk _ (X (s,.u,a)),
   fun s a => Ideal.Quotient.mk _ (X (s,.v,a)),
   fun s a => Ideal.Quotient.mk _ (X (s,.w,a))⟩

theorem universal_coordinates (q : Table K) (F : Set Var) (x : Var) :
    (universal q F).coordinates x = Ideal.Quotient.mk _ (X x) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

theorem universal_solves (q : Table K) (F : Set Var) :
    (universal q F).Solves := by
  intro a b c
  have he : equation K Vertex Term a b c ∈ fixedIdeal q F :=
    Ideal.mem_sup_left (Ideal.subset_span ⟨(a,b,c),rfl⟩)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr he
  simp only [equation,map_sub,map_sum,map_mul] at hz
  have ht : Ideal.Quotient.mk (fixedIdeal q F)
      (C (matrixMultiplicationEntry K a b c)) =
      matrixMultiplicationEntry (RestrictedRing q F) a b c := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  rw [ht] at hz
  exact sub_eq_zero.mp hz

theorem universal_fixes (q : Table K) (F : Set Var) :
    Fixes ((Ideal.Quotient.mk (fixedIdeal q F)).comp C) q F (universal q F) := by
  intro x hx
  have hm : X x - C (q.coordinates x) ∈ fixedIdeal q F :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨⟨x,hx⟩,rfl⟩)
  have hz := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_sub,sub_eq_zero] at hz
  simpa only [universal_coordinates,RingHom.comp_apply] using hz

section Evaluation
variable {R : Type*} [CommRing R]

def evaluate (f : K →+* R) (q : Table K) (F : Set Var) (d : Table R)
    (hd : d.Solves) (hf : Fixes f q F d) : RestrictedRing q F →+* R :=
  Ideal.Quotient.lift _ (eval₂Hom f d.coordinates) (by
    have h : fixedIdeal q F ≤ RingHom.ker (eval₂Hom f d.coordinates) := by
      apply sup_le
      · apply Ideal.span_le.mpr
        rintro _ ⟨⟨a,b,c⟩,rfl⟩
        change eval₂Hom f d.coordinates (equation K Vertex Term a b c) = 0
        rw [Brent.BinaryScheme.eval₂_equation,hd a b c,sub_self]
      · apply Ideal.span_le.mpr
        rintro _ ⟨⟨x,hx⟩,rfl⟩
        change eval₂Hom f d.coordinates (X x - C (q.coordinates x)) = 0
        simp only [map_sub,eval₂Hom_X',eval₂Hom_C,hf x hx,sub_self]
    exact fun _ hp => h hp)

@[simp] theorem evaluate_X (f : K →+* R) (q : Table K) (F : Set Var)
    (d : Table R) (hd : d.Solves) (hf : Fixes f q F d) (x : Var) :
    evaluate f q F d hd hf (Ideal.Quotient.mk _ (X x)) = d.coordinates x := by
  simp [evaluate]

@[simp] theorem evaluate_C (f : K →+* R) (q : Table K) (F : Set Var)
    (d : Table R) (hd : d.Solves) (hf : Fixes f q F d) (a : K) :
    evaluate f q F d hd hf (Ideal.Quotient.mk _ (C a)) = f a := by
  simp [evaluate]

theorem coordinates_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (d : Table A) (x : Var) :
    (d.map f).coordinates x = f (d.coordinates x) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

theorem universal_map_evaluate (f : K →+* R) (q : Table K) (F : Set Var)
    (d : Table R) (hd : d.Solves) (hf : Fixes f q F d) :
    (universal q F).map (evaluate f q F d hd hf) = d := by
  apply Brent.BinaryScheme.decomposition_ext <;> funext s a
  · exact evaluate_X f q F d hd hf (s,.u,a)
  · exact evaluate_X f q F d hd hf (s,.v,a)
  · exact evaluate_X f q F d hd hf (s,.w,a)

theorem hom_ext {q : Table K} {F : Set Var}
    (f g : RestrictedRing q F →+* R)
    (hc : ∀ a : K, f (Ideal.Quotient.mk _ (C a)) =
      g (Ideal.Quotient.mk _ (C a)))
    (hx : ∀ x : Var, f (Ideal.Quotient.mk _ (X x)) =
      g (Ideal.Quotient.mk _ (X x))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · exact hx

end Evaluation

def mark (q : Table K) (F : Set Var) (hq : q.Solves) :
    RestrictedRing q F →+* K :=
  evaluate (RingHom.id K) q F q hq (fun _ _ => rfl)

theorem mark_surjective (q : Table K) (F : Set Var) (hq : q.Solves) :
    Function.Surjective (mark q F hq) := by
  intro a
  exact ⟨Ideal.Quotient.mk _ (C a),evaluate_C _ _ _ _ _ _ a⟩

abbrev markedIdeal (q : Table K) (F : Set Var) (hq : q.Solves) :=
  RingHom.ker (mark q F hq)

instance markedIdeal_isMaximal (q : Table K) (F : Set Var) (hq : q.Solves) :
    (markedIdeal q F hq).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (mark_surjective q F hq)

abbrev MarkedLocal (q : Table K) (F : Set Var) (hq : q.Solves) :=
  Localization.AtPrime (markedIdeal q F hq)

end
end Brent.Paper2.RestrictedOrbits

#print axioms Brent.Paper2.RestrictedOrbits.universal_solves
#print axioms Brent.Paper2.RestrictedOrbits.universal_fixes
#print axioms Brent.Paper2.RestrictedOrbits.universal_map_evaluate
#print axioms Brent.Paper2.RestrictedOrbits.hom_ext
