import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Polynomial closure points admit valuation specializations of the
actual parameter functions. No irreducibility, curve-selection, finite
extension, or discreteness assumption is required. We use the product
ring of functions on the parameter set; a prime avoiding the polynomial
functions nonzero at the proposed closure point supplies a field.
The ideal of its marked polynomial image is dominated by a valuation
subring using the actual Mathlib domination theorem. -/
namespace Brent.Paper2.Early.FamilyDegeneration.ClosureValuation
open MvPolynomial
universe u v w
variable {k : Type u} [Field k] {P : Type v} {ι : Type w}

def polynomialFunctions (X : P → ι → k) : MvPolynomial ι k →+* (P → k) where
  toFun f p := eval (X p) f
  map_one' := by funext p; exact map_one _
  map_zero' := by funext p; exact map_zero _
  map_mul' f g := by funext p; exact map_mul _ _ _
  map_add' f g := by funext p; exact map_add _ _ _

/-- The affine Zariski closure in its vanishing-polynomial formulation. -/
def InClosure (X : P → ι → k) (y : ι → k) : Prop :=
  ∀ f : MvPolynomial ι k, (∀ p, eval (X p) f = 0) → eval y f = 0

def allowed (X : P → ι → k) (y : ι → k) : Submonoid (P → k) where
  carrier := {g | ∃ f : MvPolynomial ι k, polynomialFunctions X f = g ∧ eval y f ≠ 0}
  one_mem' := ⟨1, map_one _, by simp⟩
  mul_mem' := by
    rintro a b ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    exact ⟨f*g,map_mul _ _ _,by rw [map_mul]; exact mul_ne_zero hf hg⟩

theorem zero_not_allowed (X : P → ι → k) (y : ι → k)
    (hy : InClosure X y) : (0 : P → k) ∉ allowed X y := by
  rintro ⟨f,hf,hn⟩
  apply hn
  apply hy
  intro p
  exact congrFun hf p

/-- A valuation model of the marked polynomial point. The ring hom
preserves every pointwise polynomial equality, including the
multiplicative inverse equations of parameter denominators. -/
structure Arc (X : P → ι → k) (y : ι → k) where
  K : Type (max u v)
  [field : Field K]
  map : (P → k) →+* K
  ring : ValuationSubring K
  integral : ∀ f : MvPolynomial ι k, map (polynomialFunctions X f) ∈ ring
  markedZero : ∀ f : MvPolynomial ι k, eval y f = 0 →
    map (polynomialFunctions X f) ∈ ring.nonunits

attribute [instance] Arc.field

noncomputable section

/-- A genuine field-and-valuation realization of every affine closure
point. This proof does not assume the desired specialization exists. -/
theorem exists_arc (X : P → ι → k) (y : ι → k) (hy : InClosure X y) :
    Nonempty (Arc X y) := by
  classical
  let S := allowed X y
  have hd : Disjoint ((⊥ : Ideal (P → k)) : Set (P → k)) (S : Set (P → k)) := by
    rw [Set.disjoint_left]
    intro a ha hs
    have hz : a = 0 := Ideal.mem_bot.mp ha
    subst a
    exact zero_not_allowed X y hy hs
  obtain ⟨Q,hQ,_,hdis⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (P → k)) S hd
  letI : Q.IsPrime := hQ
  let B := (P → k) ⧸ Q
  let K := FractionRing B
  let φ : (P → k) →+* K := (algebraMap B K).comp (Ideal.Quotient.mk Q)
  let g : MvPolynomial ι k →+* K := φ.comp (polynomialFunctions X)
  have hker : RingHom.ker g ≤ RingHom.ker (eval y) := by
    intro f hf
    change eval y f = 0
    by_contra hn
    have hs : polynomialFunctions X f ∈ S := ⟨f,rfl,hn⟩
    have he : algebraMap B K (Ideal.Quotient.mk Q (polynomialFunctions X f)) = 0 := hf
    have hz : Ideal.Quotient.mk Q (polynomialFunctions X f) = 0 :=
      (IsFractionRing.injective B K) (by simpa only [map_zero] using he)
    have hmem : polynomialFunctions X f ∈ Q := (Ideal.Quotient.eq_zero_iff_mem).mp hz
    exact (Set.disjoint_left.mp hdis) hmem hs
  let A : Subring K := g.range
  let j : MvPolynomial ι k →+* A := g.rangeRestrict
  let I : Ideal A := (RingHom.ker (eval y)).map j
  have hker' : RingHom.ker j ≤ RingHom.ker (eval y) := by
    intro f hf
    apply hker
    exact congrArg Subtype.val (show j f = 0 from hf)
  have hI : I ≠ ⊤ := by
    intro he
    have hc := Ideal.comap_map_of_surjective' j g.rangeRestrict_surjective (RingHom.ker (eval y))
    change I.comap j = RingHom.ker (eval y) ⊔ RingHom.ker j at hc
    rw [he,Ideal.comap_top,sup_eq_left.mpr hker'] at hc
    have h1 : (1 : MvPolynomial ι k) ∈ RingHom.ker (eval y) := by rw [← hc]; trivial
    exact one_ne_zero (by simpa using h1)
  obtain ⟨R,hAR,hIR⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨⟨K, inferInstance, φ,R,?_,?_⟩⟩
  · intro f
    exact hAR ⟨f,rfl⟩
  · intro f hf
    have hm : j f ∈ I := Ideal.mem_map_of_mem j hf
    exact hIR ⟨j f,hm,rfl⟩

def constHom (P : Type v) : k →+* (P → k) where
  toFun a _ := a
  map_one' := rfl
  map_zero' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem constants_integral {X : P → ι → k} {y : ι → k} (A : Arc X y) (a : k) :
    A.map (constHom P a) ∈ A.ring := by
  have h := A.integral (C a)
  have he : polynomialFunctions X (C a) = constHom P a := by
    funext p
    exact eval_C _ _
  rwa [he] at h

theorem coordinate_integral {X : P → ι → k} {y : ι → k} (A : Arc X y) (i : ι) :
    A.map (fun p => X p i) ∈ A.ring := by
  have h := A.integral (MvPolynomial.X i)
  have he : polynomialFunctions X (MvPolynomial.X i) = fun p => X p i := by
    funext p
    exact eval_X _ _
  rwa [he] at h

/-- If a coordinate or a wedge polynomial vanishes at the target, its
value on the actual generic parameter functions is a nonunit. -/
theorem coordinate_zero {X : P → ι → k} {y : ι → k} (A : Arc X y)
    (i : ι) (h : y i = 0) :
    A.map (fun p => X p i) ∈ A.ring.nonunits := by
  have e : eval y (MvPolynomial.X i) = 0 := by simpa using h
  have H := A.markedZero (MvPolynomial.X i) e
  have he : polynomialFunctions X (MvPolynomial.X i) = fun p => X p i := by
    funext p
    exact eval_X _ _
  rwa [he] at H

theorem wedge_zero {X : P → ι → k} {y : ι → k} (A : Arc X y)
    (i j a b : ι) (h : y i * y j - y a * y b = 0) :
    A.map (fun p => X p i * X p j - X p a * X p b) ∈ A.ring.nonunits := by
  let f : MvPolynomial ι k := MvPolynomial.X i * MvPolynomial.X j -
    MvPolynomial.X a * MvPolynomial.X b
  have e : eval y f = 0 := by simpa [f] using h
  have H := A.markedZero f e
  have he : polynomialFunctions X f =
      fun p => X p i * X p j - X p a * X p b := by
    funext p
    simp [polynomialFunctions,f]
  rwa [he] at H

/-- All nonzero pointwise parameter functions remain nonzero in the
valuation field, because the pointwise reciprocal is an actual
multiplicative inverse in the function ring. -/
theorem map_nonzero {X : P → ι → k} {y : ι → k} (A : Arc X y)
    (f : P → k) (hf : ∀ p, f p ≠ 0) : A.map f ≠ 0 := by
  have e : f * (fun p => (f p)⁻¹) = 1 := by
    funext p
    exact mul_inv_cancel₀ (hf p)
  intro hz
  have h := congrArg A.map e
  rw [map_mul,hz,zero_mul,map_one] at h
  exact zero_ne_one h

def constantInRing {X : P → ι → k} {y : ι → k} (A : Arc X y) : k →+* A.ring :=
  (A.map.comp (constHom P)).codRestrict A.ring.toSubring (constants_integral A)

def constantResidue {X : P → ι → k} {y : ι → k} (A : Arc X y) :
    k →+* IsLocalRing.ResidueField A.ring :=
  (IsLocalRing.residue A.ring).comp (constantInRing A)

theorem constantResidue_injective {X : P → ι → k} {y : ι → k} (A : Arc X y) :
    Function.Injective (constantResidue A) := (constantResidue A).injective

end
end Brent.Paper2.Early.FamilyDegeneration.ClosureValuation
