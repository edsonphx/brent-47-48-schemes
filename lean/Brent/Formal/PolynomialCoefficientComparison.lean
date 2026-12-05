import Brent.Formal.TruncatedPolynomialComparison
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.MvPolynomial.Eval

/-! A surjective coefficient reduction extends to polynomial quotients
with their original relation ideals. The kernel is the extension of
the coefficient kernel, plus the relation ideal. This is the finite
coefficient step of the mixed-adic comparison. -/
namespace Brent.Formal.PolynomialCoefficientComparison
open MvPolynomial
open scoped BigOperators
noncomputable section

variable {σ A B D : Type*} [CommRing A] [CommRing B] [CommRing D]
variable (f : A →+* B)

abbrev Pmap : MvPolynomial σ A →+* MvPolynomial σ B := MvPolynomial.map f

theorem kernel_map :
    RingHom.ker (Pmap (σ:=σ) f) = (RingHom.ker f).map (C : A →+* MvPolynomial σ A) := by
  classical
  apply le_antisymm
  · intro q hq
    have hc (d : σ →₀ ℕ) : q.coeff d ∈ RingHom.ker f := by
      have hzero : MvPolynomial.map f q = 0 := hq
      change f (q.coeff d) = 0
      rw [← MvPolynomial.coeff_map, hzero, MvPolynomial.coeff_zero]
    rw [q.as_sum]
    apply Ideal.sum_mem
    intro d hd
    rw [MvPolynomial.monomial_eq]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem C (hc d))
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change MvPolynomial.map f (C a) = 0
    rw [MvPolynomial.map_C, RingHom.mem_ker.mp ha,map_zero]

theorem map_variables :
    (MvPolynomial.idealOfVars σ A).map (Pmap (σ:=σ) f) =
      MvPolynomial.idealOfVars σ B := by
  change (Ideal.span (Set.range (X : σ → MvPolynomial σ A))).map (Pmap f) =
    Ideal.span (Set.range (X : σ → MvPolynomial σ B))
  rw [Ideal.map_span,← Set.range_comp]
  have he : Pmap (σ:=σ) f ∘ X = X := by
    funext x
    exact MvPolynomial.map_X f x
  rw [he]

variable (L : Ideal (MvPolynomial σ A))

def extendedIdeal : Ideal (MvPolynomial σ A) :=
  L ⊔ (RingHom.ker f).map C

def reduce : MvPolynomial σ A →+* (MvPolynomial σ B ⧸ L.map (Pmap f)) :=
  (Ideal.Quotient.mk _).comp (Pmap f)

theorem reduce_kernel (hf : Function.Surjective f) :
    RingHom.ker (reduce f L) = extendedIdeal f L := by
  rw [reduce,← RingHom.comap_ker,Ideal.mk_ker,
    Ideal.comap_map_of_surjective' _ (MvPolynomial.map_surjective f hf),
    kernel_map,extendedIdeal]

theorem reduce_surjective (hf : Function.Surjective f) :
    Function.Surjective (reduce f L) :=
  Ideal.Quotient.mk_surjective.comp (MvPolynomial.map_surjective f hf)

def finiteEquiv (hf : Function.Surjective f) :
    (MvPolynomial σ A ⧸ extendedIdeal f L) ≃+*
      (MvPolynomial σ B ⧸ L.map (Pmap f)) :=
  (Ideal.quotEquivOfEq (reduce_kernel f L hf).symm).trans
    (RingHom.quotientKerEquivOfSurjective (f:=reduce f L) (reduce_surjective f L hf))

@[simp] theorem finiteEquiv_mk (hf : Function.Surjective f) (q : MvPolynomial σ A) :
    finiteEquiv f L hf (Ideal.Quotient.mk _ q) = Ideal.Quotient.mk _ (Pmap f q) := by
  simp only [finiteEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- On original polynomials the comparison is the actual coefficient
map, even when equations and variable powers are present. -/
theorem map_relation_and_variables (n : Nat) :
    (L ⊔ MvPolynomial.idealOfVars σ A ^ n).map (Pmap f) =
      L.map (Pmap f) ⊔ MvPolynomial.idealOfVars σ B ^ n := by
  rw [Ideal.map_sup,Ideal.map_pow,map_variables]

theorem extendedIdeal_mono {T : Ideal (MvPolynomial σ A)} (h : L ≤ T) :
    extendedIdeal f L ≤ extendedIdeal f T :=
  sup_le_sup h le_rfl

theorem finiteEquiv_compatible (hf : Function.Surjective f)
    {T : Ideal (MvPolynomial σ A)} (h : L ≤ T) :
    (Ideal.Quotient.factor (Ideal.map_mono (f:=Pmap f) h)).comp (finiteEquiv f L hf).toRingHom =
      (finiteEquiv f T hf).toRingHom.comp (Ideal.Quotient.factor (extendedIdeal_mono f L h)) := by
  apply RingHom.ext
  intro z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.factor (Ideal.map_mono (f:=Pmap f) h)
      (finiteEquiv f L hf (Ideal.Quotient.mk (extendedIdeal f L) q)) =
    finiteEquiv f T hf
      (Ideal.Quotient.factor (extendedIdeal_mono f L h)
        (Ideal.Quotient.mk (extendedIdeal f L) q))
  simp only [finiteEquiv_mk, Ideal.Quotient.factor_mk]

/-- A coefficient map into a common finite quotient gives a direct
comparison of the two polynomial quotient rings. The equality of
the images of the actual relation ideals is an explicit hypothesis. -/
def compareThrough (g : D →+* B) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (T : Ideal (MvPolynomial σ D))
    (h : L.map (Pmap f) = T.map (Pmap g)) :
    (MvPolynomial σ A ⧸ extendedIdeal f L) ≃+*
      (MvPolynomial σ D ⧸ extendedIdeal g T) :=
  (finiteEquiv f L hf).trans ((Ideal.quotEquivOfEq h).trans (finiteEquiv g T hg).symm)

theorem compareThrough_mk (g : D →+* B) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (T : Ideal (MvPolynomial σ D))
    (h : L.map (Pmap f) = T.map (Pmap g))
    (q : MvPolynomial σ A) (r : MvPolynomial σ D)
    (he : Pmap f q = Pmap g r) :
    compareThrough f L g hf hg T h (Ideal.Quotient.mk _ q) =
      Ideal.Quotient.mk _ r := by
  apply (finiteEquiv g T hg).injective
  change finiteEquiv g T hg ((finiteEquiv g T hg).symm
    (Ideal.quotEquivOfEq h (finiteEquiv f L hf (Ideal.Quotient.mk _ q)))) =
      finiteEquiv g T hg (Ideal.Quotient.mk _ r)
  rw [RingEquiv.apply_symm_apply,finiteEquiv_mk,finiteEquiv_mk,he]
  rfl

end
end Brent.Formal.PolynomialCoefficientComparison
