import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs

/-! Generic regular values and their unique characteristic-zero lifts.
These declarations do not depend on physical data or rank certificates. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
noncomputable section
variable {R F E : Type*} [CommRing R] [Field F] [Field E]
local instance : DecidableEq F := Classical.decEq F
local instance : DecidableEq E := Classical.decEq E

structure Context (R F E : Type*) [CommRing R] [Field F] [Field E] where
  emb : R →+* F
  mark : R →+* E
  inj : Function.Injective emb
  unit : ∀ x : R, mark x ≠ 0 → IsUnit x

variable (C : Context R F E)

def At (x : F) (q : E) : Prop :=
  ∃ r : R, C.emb r=x ∧ C.mark r=q

theorem ofRing (r : R) : At C (C.emb r) (C.mark r) := ⟨r,rfl,rfl⟩

theorem zero : At C 0 0 := ⟨0,map_zero _,map_zero _⟩
theorem one : At C 1 1 := ⟨1,map_one _,map_one _⟩
theorem nat (n : Nat) : At C (n : F) (n : E) :=
  ⟨(n : R),map_natCast _ _,map_natCast _ _⟩
theorem int (n : Int) : At C (n : F) (n : E) :=
  ⟨(n : R),map_intCast _ _,map_intCast _ _⟩

theorem add {x y : F} {a b : E} (hx : At C x a) (hy : At C y b) :
    At C (x+y) (a+b) := by
  obtain ⟨r,hr,hm⟩ := hx
  obtain ⟨s,hs,hn⟩ := hy
  exact ⟨r+s,by rw [map_add,hr,hs],by rw [map_add,hm,hn]⟩

theorem neg {x : F} {a : E} (hx : At C x a) : At C (-x) (-a) := by
  obtain ⟨r,hr,hm⟩ := hx
  exact ⟨-r,by rw [map_neg,hr],by rw [map_neg,hm]⟩

theorem sub {x y : F} {a b : E} (hx : At C x a) (hy : At C y b) :
    At C (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using add C hx (neg C hy)

theorem mul {x y : F} {a b : E} (hx : At C x a) (hy : At C y b) :
    At C (x*y) (a*b) := by
  obtain ⟨r,hr,hm⟩ := hx
  obtain ⟨s,hs,hn⟩ := hy
  exact ⟨r*s,by rw [map_mul,hr,hs],by rw [map_mul,hm,hn]⟩

theorem pow {x : F} {a : E} (hx : At C x a) (n : Nat) :
    At C (x^n) (a^n) := by
  obtain ⟨r,hr,hm⟩ := hx
  exact ⟨r^n,by rw [map_pow,hr],by rw [map_pow,hm]⟩

theorem inv {x : F} {a : E} (hx : At C x a) (ha : a≠0) :
    At C x⁻¹ a⁻¹ := by
  obtain ⟨r,hr,hm⟩ := hx
  let u := (C.unit r (hm.symm ▸ ha)).unit
  have hu : (u : R)=r := (C.unit r (hm.symm ▸ ha)).unit_spec
  have he : C.emb (u : R)=x := by rw [hu,hr]
  have hq : C.mark (u : R)=a := by rw [hu,hm]
  refine ⟨↑u⁻¹,?_,?_⟩
  · have h := congrArg C.emb (Units.mul_inv u)
    rw [map_mul,he,map_one] at h
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h)
  · have h := congrArg C.mark (Units.mul_inv u)
    rw [map_mul,hq,map_one] at h
    exact eq_inv_of_mul_eq_one_left (by simpa [mul_comm] using h)

theorem div {x y : F} {a b : E} (hx : At C x a) (hy : At C y b)
    (hb : b≠0) : At C (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using mul C hx (inv C hy hb)

theorem sum {I : Type*} (s : Finset I) (x : I → F) (q : I → E)
    (h : ∀ i ∈ s, At C (x i) (q i)) :
    At C (∑ i ∈ s,x i) (∑ i ∈ s,q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero C
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add C (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A regular value with zero image has zero residue and zero lift.
This is the exact descent step for full-field identities. -/
theorem zero_lift {x : R} (h : C.emb x=0) : x=0 :=
  C.inj (by simpa using h)

noncomputable def lift {x : F} {q : E} (h : At C x q) : R :=
  Classical.choose h

theorem lift_emb {x : F} {q : E} (h : At C x q) : C.emb (lift C h)=x :=
  (Classical.choose_spec h).1

theorem lift_mark {x : F} {q : E} (h : At C x q) : C.mark (lift C h)=q :=
  (Classical.choose_spec h).2

theorem lift_unique {x : F} {q : E} (h : At C x q) (r : R)
    (hr : C.emb r=x) : lift C h=r :=
  C.inj ((lift_emb C h).trans hr.symm)

end
end Brent.Paper2.Nonlinear.ModularRegularAt
