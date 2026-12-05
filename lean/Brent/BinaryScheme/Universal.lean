import Brent.CoordinateRing
import Brent.Deformations
import Brent.FamilyTangents

/-! The universal ordered Brent point and its functorial evaluation over
arbitrary coefficient rings. This is the same equation quotient as
Brent.CoordinateRing, not a reduced solution variety. -/
namespace Brent.BinaryScheme
open MvPolynomial
open scoped BigOperators

/-- Universe-polymorphic component extensionality for the universal scheme. -/
theorem decomposition_ext {A β κ : Type*} {d e : Decomposition A β κ}
    (hu : d.u = e.u) (hv : d.v = e.v) (hw : d.w = e.w) : d = e := by
  cases d
  cases e
  simp_all

section Universal
variable {R α ι : Type*} [CommRing R] [DecidableEq α] [Fintype ι]

noncomputable def universal : Decomposition (CoordinateRing R α ι) α ι :=
  ⟨fun s a => Ideal.Quotient.mk _ (X (s,.u,a)),
   fun s a => Ideal.Quotient.mk _ (X (s,.v,a)),
   fun s a => Ideal.Quotient.mk _ (X (s,.w,a))⟩

theorem universal_solves : (universal (R:=R) (α:=α) (ι:=ι)).Solves := by
  intro a b c
  have he : equation R α ι a b c ∈ brentIdeal R α ι :=
    Ideal.subset_span ⟨(a,b,c),rfl⟩
  have hz := (Ideal.Quotient.eq_zero_iff_mem.mpr he)
  simp only [equation, map_sub, map_sum, map_mul] at hz
  have ht : Ideal.Quotient.mk (brentIdeal R α ι)
      (C (matrixMultiplicationEntry R a b c)) =
      matrixMultiplicationEntry (CoordinateRing R α ι) a b c := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  rw [ht] at hz
  exact sub_eq_zero.mp hz

theorem universal_coordinates (x : Variable α ι) :
    (universal (R:=R)).coordinates x = Ideal.Quotient.mk _ (X x) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

variable {S : Type*} [CommRing S]

theorem eval₂_equation (f : R →+* S) (d : Decomposition S α ι)
    (a b c : α × α) :
    eval₂Hom f d.coordinates (equation R α ι a b c) =
      d.entry a b c - matrixMultiplicationEntry S a b c := by
  simp only [equation,map_sub,map_sum,map_mul,eval₂Hom_X',eval₂Hom_C,
    Decomposition.coordinates,Decomposition.entry]
  congr 1
  unfold matrixMultiplicationEntry
  split_ifs <;> simp

noncomputable def evaluate (f : R →+* S) (d : Decomposition S α ι) (hd : d.Solves) :
    CoordinateRing R α ι →+* S :=
  Ideal.Quotient.lift _ (eval₂Hom f d.coordinates) (by
    have h : brentIdeal R α ι ≤ RingHom.ker (eval₂Hom f d.coordinates) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨a,b,c⟩,rfl⟩
      change eval₂Hom f d.coordinates (equation R α ι a b c) = 0
      rw [eval₂_equation,hd a b c,sub_self]
    exact fun _ hp => h hp)

@[simp] theorem evaluate_X (f : R →+* S) (d : Decomposition S α ι)
    (hd : d.Solves) (x : Variable α ι) :
    evaluate f d hd (Ideal.Quotient.mk _ (X x)) = d.coordinates x := by
  simp [evaluate]

@[simp] theorem evaluate_C (f : R →+* S) (d : Decomposition S α ι)
    (hd : d.Solves) (a : R) :
    evaluate f d hd (Ideal.Quotient.mk _ (C a)) = f a := by
  simp [evaluate]

theorem universal_map_evaluate (f : R →+* S)
    (d : Decomposition S α ι) (hd : d.Solves) :
    (universal (R:=R)).map (evaluate f d hd) = d := by
  apply decomposition_ext <;> funext s a
  · exact evaluate_X f d hd (s,.u,a)
  · exact evaluate_X f d hd (s,.v,a)
  · exact evaluate_X f d hd (s,.w,a)

theorem hom_ext (f g : CoordinateRing R α ι →+* S)
    (hc : ∀ a : R, f (Ideal.Quotient.mk _ (C a)) =
      g (Ideal.Quotient.mk _ (C a)))
    (hx : ∀ x : Variable α ι, f (Ideal.Quotient.mk _ (X x)) =
      g (Ideal.Quotient.mk _ (X x))) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · exact hx

end Universal
end Brent.BinaryScheme
