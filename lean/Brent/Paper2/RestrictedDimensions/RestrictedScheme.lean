import Brent.BinaryScheme.Universal
import Brent.EmbeddingDimension
import Brent.Paper2.Early.RationalFamilies.Surface1
import Brent.Paper2.Early.RationalFamilies.Surface2
import Brent.Paper2.Early.RationalFamilies.Surface3
import Brent.Paper2.Early.RationalFamilies.Surface4

/-! RESTRICTED_DIMENSIONS, item 7. The original fixed-external-factor fibre.
No radical, tangent cone, or formal completion is substituted for its ring.
The twelve variable summands are labelled by their original zero-based indices. -/
namespace Brent.Paper2.RestrictedDimensions
open Brent.Paper2.Early.RationalFamilies
open MvPolynomial
open scoped BigOperators

def support (c : Fin 4) : Finset Terms :=
  ![Surface1.support, Surface2.support, Surface3.support, Surface4.support] c

def active (c : Fin 4) : Fin 12 → Terms :=
  ![![3,16,33,39,8,24,27,34,11,18,21,31],
    ![3,16,33,39,8,24,27,34,14,37,43,47],
    ![3,16,33,39,11,18,21,31,14,37,43,47],
    ![8,24,27,34,11,18,21,31,14,37,43,47]] c

theorem active_injective (c : Fin 4) : Function.Injective (active c) := by
  fin_cases c <;> decide +kernel

theorem active_image (c : Fin 4) :
    Finset.univ.image (active c) = support c := by
  fin_cases c <;> decide +kernel

def restrict {R : Type*} (c : Fin 4) (p : Dec R) :
    Decomposition R (Fin 4) (Fin 12) :=
  ⟨fun s => p.u (active c s), fun s => p.v (active c s),
    fun s => p.w (active c s)⟩

theorem restrict_entry {R : Type*} [CommRing R] (c : Fin 4)
    (p : Dec R) (a b d : Entry) :
    (restrict c p).entry a b d = partialTensor (support c) p a b d := by
  classical
  unfold Decomposition.entry partialTensor restrict term
  have hfilter : Finset.univ.filter (fun s : Terms => s ∈ support c) = support c := by
    ext s
    simp
  rw [← Finset.sum_filter, hfilter, ← active_image c]
  rw [Finset.sum_image (fun i _ j _ hij => active_injective c hij)]

abbrev RestrictedVariable := Variable (Fin 4) (Fin 12)

theorem restricted_variable_count : Fintype.card RestrictedVariable = 576 := by
  decide

section ActualRing
variable {K : Type*} [Field K]
variable (p : Decomposition K (Fin 4) (Fin 12))

/-- Exact equations after substituting the fixed external factors of the
marked decomposition. The target is the marked partial tensor, not the
matrix multiplication tensor for an unrelated twelve-term algorithm. -/
noncomputable def restrictedEquation (a b d : Entry) :
    MvPolynomial RestrictedVariable K :=
  (∑ s : Fin 12, X (s,.u,a) * X (s,.v,b) * X (s,.w,d)) -
    C (p.entry a b d)

noncomputable def restrictedIdeal : Ideal (MvPolynomial RestrictedVariable K) :=
  Ideal.span (Set.range (fun e : EquationIndex (Fin 4) =>
    restrictedEquation p e.1 e.2.1 e.2.2))

abbrev RestrictedRing := MvPolynomial RestrictedVariable K ⧸ restrictedIdeal p

variable {A : Type*} [CommRing A]

theorem eval_restrictedEquation (f : K →+* A)
    (q : Decomposition A (Fin 4) (Fin 12)) (a b d : Entry) :
    eval₂Hom f q.coordinates (restrictedEquation p a b d) =
      q.entry a b d - f (p.entry a b d) := by
  simp [restrictedEquation, Decomposition.entry, Decomposition.coordinates]

/-- Universal evaluation, valid even on nonreduced coefficient rings. -/
noncomputable def evaluateRestricted (f : K →+* A)
    (q : Decomposition A (Fin 4) (Fin 12))
    (hq : ∀ a b d, q.entry a b d = f (p.entry a b d)) :
    RestrictedRing p →+* A :=
  Ideal.Quotient.lift _ (eval₂Hom f q.coordinates) (by
    have h : restrictedIdeal p ≤ RingHom.ker (eval₂Hom f q.coordinates) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨a,b,d⟩,rfl⟩
      change eval₂Hom f q.coordinates (restrictedEquation p a b d) = 0
      rw [eval_restrictedEquation,hq a b d,sub_self]
    exact fun _ hp => h hp)

@[simp] theorem evaluateRestricted_X (f : K →+* A)
    (q : Decomposition A (Fin 4) (Fin 12))
    (hq : ∀ a b d, q.entry a b d = f (p.entry a b d))
    (x : RestrictedVariable) :
    evaluateRestricted p f q hq (Ideal.Quotient.mk _ (X x)) = q.coordinates x := by
  simp [evaluateRestricted]

@[simp] theorem evaluateRestricted_C (f : K →+* A)
    (q : Decomposition A (Fin 4) (Fin 12))
    (hq : ∀ a b d, q.entry a b d = f (p.entry a b d)) (z : K) :
    evaluateRestricted p f q hq (Ideal.Quotient.mk _ (C z)) = f z := by
  simp [evaluateRestricted]

noncomputable def restrictedMark : RestrictedRing p →+* K :=
  evaluateRestricted p (RingHom.id K) p (fun _ _ _ => rfl)

theorem restrictedMark_surjective : Function.Surjective (restrictedMark p) := by
  intro z
  refine ⟨Ideal.Quotient.mk _ (C z), ?_⟩
  simp [restrictedMark]

noncomputable def restrictedMarkIdeal : Ideal (RestrictedRing p) :=
  RingHom.ker (restrictedMark p)

instance restrictedMarkIdeal_isMaximal : (restrictedMarkIdeal p).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (restrictedMark_surjective p)

abbrev RestrictedLocalRing := Localization.AtPrime (restrictedMarkIdeal p)

/-- The actual restricted Jacobian, with all 4096 rows and 576 columns. -/
def restrictedJacobian : Matrix (EquationIndex (Fin 4)) RestrictedVariable K :=
  fun e x => p.jacobianColumn x e.1 e.2.1 e.2.2

end ActualRing

section Original
variable {K : Type*} [Field K] [CharZero K]

def specialParameter (i : Fin 2) : K := ![1/4,2] i

theorem specialParameter_ne (i : Fin 2) : specialParameter (K:=K) i ≠ 0 := by
  fin_cases i <;> norm_num [specialParameter]

def marked (i : Fin 2) : Dec K := point Lwh.family (specialParameter i)

def restrictedPoint (i : Fin 2) (c : Fin 4) := restrict c (marked (K:=K) i)

def surface (c : Fin 4) (t h : K) : Dec K :=
  ![Surface1.surface t h,Surface2.surface t h,
    Surface3.surface t h,Surface4.surface t h] c

def chartDen (c : Fin 4) : Coeffs :=
  ![Chart1.family.den,Chart2.family.den,Chart3.family.den,Chart4.family.den] c

theorem surface_solves (c : Fin 4) (t h : K) (ht : t ≠ 0)
    (hh : eval h (chartDen c) ≠ 0) : (surface c t h).Solves := by
  fin_cases c
  · exact Surface1.solves t h ht hh
  · exact Surface2.solves t h ht hh
  · exact Surface3.solves t h ht hh
  · exact Surface4.solves t h ht hh

theorem surface_zero (c : Fin 4) (t : K) (ht : t ≠ 0) :
    surface c t 0 = point Lwh.family t := by
  fin_cases c
  · exact Surface1.surface_zero t ht
  · exact Surface2.surface_zero t ht
  · exact Surface3.surface_zero t ht
  · exact Surface4.surface_zero t ht

theorem surface_fixed (c : Fin 4) (t h : K) (s : Terms)
    (hs : s ∉ support c) (a : Entry) :
    (surface c t h).u s a = (point Lwh.family t).u s a ∧
    (surface c t h).v s a = (point Lwh.family t).v s a ∧
    (surface c t h).w s a = (point Lwh.family t).w s a := by
  fin_cases c
  · change s ∉ Surface1.support at hs
    change (Surface1.surface t h).u s a = _ ∧
      (Surface1.surface t h).v s a = _ ∧ (Surface1.surface t h).w s a = _
    simp [Surface1.surface, patch, hs]
  · change s ∉ Surface2.support at hs
    change (Surface2.surface t h).u s a = _ ∧
      (Surface2.surface t h).v s a = _ ∧ (Surface2.surface t h).w s a = _
    simp [Surface2.surface, patch, hs]
  · change s ∉ Surface3.support at hs
    change (Surface3.surface t h).u s a = _ ∧
      (Surface3.surface t h).v s a = _ ∧ (Surface3.surface t h).w s a = _
    simp [Surface3.surface, patch, hs]
  · change s ∉ Surface4.support at hs
    change (Surface4.surface t h).u s a = _ ∧
      (Surface4.surface t h).v s a = _ ∧ (Surface4.surface t h).w s a = _
    simp [Surface4.surface, patch, hs]

theorem marked_solves (i : Fin 2) : (marked (K:=K) i).Solves := by
  unfold marked
  apply Lwh.solves
  fin_cases i <;> norm_num [specialParameter,Lwh.family,eval]

/-- The fixed-t chart is an exact family in the actual restricted fibre.
This asserts the tensor identity, not a dimension estimate. -/
theorem restricted_surface_tensor (i : Fin 2) (c : Fin 4) (h : K)
    (hh : eval h (chartDen c) ≠ 0) (a b d : Entry) :
    (restrict c (surface c (specialParameter i) h)).entry a b d =
      (restrictedPoint (K:=K) i c).entry a b d := by
  let t : K := specialParameter i
  let P : Dec K := marked i
  let Q := surface c t h
  have hf : patch (support c) P Q = Q :=
    patch_eq _ _ _
      (fun s a hs => (surface_fixed c t h s hs a).1)
      (fun s a hs => (surface_fixed c t h s hs a).2.1)
      (fun s a hs => (surface_fixed c t h s hs a).2.2)
  have he := partial_eq_of_exact (support c) P Q
    (marked_solves i) (surface_solves c t h (specialParameter_ne i) hh) hf a b d
  change (restrict c Q).entry a b d = (restrict c P).entry a b d
  rw [restrict_entry,restrict_entry]
  exact he.symm

end Original
end Brent.Paper2.RestrictedDimensions

#print axioms Brent.Paper2.RestrictedDimensions.active_image
#print axioms Brent.Paper2.RestrictedDimensions.evaluateRestricted_X
#print axioms Brent.Paper2.RestrictedDimensions.restricted_surface_tensor
