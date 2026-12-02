import Brent.Paper2.Nonlinear.ModularRegularAtCore

/-! Exact transport of regular characteristic-zero identities to an
arbitrary commutative ring. The target may contain nilpotents. Only
the regular coefficient ring is mapped; the ambient field is not. -/
namespace Brent.Paper2.Nonlinear.ModularRegularAt
open scoped BigOperators
variable {R F E S : Type*} [CommRing R] [Field F] [Field E] [CommRing S]
variable (C : Context R F E) (f : R →+* S)
noncomputable section

def transport {x : F} {q : E} (h : At C x q) : S := f (lift C h)

theorem transport_of_lift {x : F} {q : E} (h : At C x q)
    (r : R) (hr : C.emb r=x) : transport C f h=f r := by
  rw [transport,lift_unique C h r hr]

theorem transport_congr {x y : F} {a b : E}
    (hx : At C x a) (hy : At C y b) (hxy : x=y) :
    transport C f hx=transport C f hy := by
  apply congrArg f
  apply C.inj
  rw [lift_emb,lift_emb,hxy]

@[simp] theorem transport_zero : transport C f (zero C)=0 := by
  rw [transport_of_lift C f _ 0 (map_zero C.emb),map_zero]

@[simp] theorem transport_one : transport C f (one C)=1 := by
  rw [transport_of_lift C f _ 1 (map_one C.emb),map_one]

@[simp] theorem transport_nat (n : Nat) : transport C f (nat C n)=(n : S) := by
  rw [transport_of_lift C f _ (n : R) (map_natCast C.emb n),map_natCast]

@[simp] theorem transport_int (n : Int) : transport C f (int C n)=(n : S) := by
  rw [transport_of_lift C f _ (n : R) (map_intCast C.emb n),map_intCast]

@[simp] theorem transport_add {x y : F} {a b : E}
    (hx : At C x a) (hy : At C y b) :
    transport C f (add C hx hy)=transport C f hx+transport C f hy := by
  rw [transport_of_lift C f _ (lift C hx+lift C hy)
    (by rw [map_add,lift_emb,lift_emb]),map_add]
  rfl

@[simp] theorem transport_neg {x : F} {a : E} (hx : At C x a) :
    transport C f (neg C hx)= -transport C f hx := by
  rw [transport_of_lift C f _ (-lift C hx) (by rw [map_neg,lift_emb]),map_neg]
  rfl

@[simp] theorem transport_sub {x y : F} {a b : E}
    (hx : At C x a) (hy : At C y b) :
    transport C f (sub C hx hy)=transport C f hx-transport C f hy := by
  rw [transport_of_lift C f _ (lift C hx-lift C hy)
    (by rw [map_sub,lift_emb,lift_emb]),map_sub]
  rfl

@[simp] theorem transport_mul {x y : F} {a b : E}
    (hx : At C x a) (hy : At C y b) :
    transport C f (mul C hx hy)=transport C f hx*transport C f hy := by
  rw [transport_of_lift C f _ (lift C hx*lift C hy)
    (by rw [map_mul,lift_emb,lift_emb]),map_mul]
  rfl

@[simp] theorem transport_pow {x : F} {a : E} (hx : At C x a) (n : Nat) :
    transport C f (pow C hx n)=(transport C f hx)^n := by
  rw [transport_of_lift C f _ ((lift C hx)^n) (by rw [map_pow,lift_emb]),map_pow]
  rfl

@[simp] theorem transport_sum {I : Type*} (s : Finset I)
    (x : I → F) (a : I → E) (h : ∀ i,At C (x i) (a i)) :
    transport C f (sum C s x a (fun i _ => h i))=
      ∑ i ∈ s,transport C f (h i) := by
  classical
  rw [transport_of_lift C f _ (∑ i ∈ s,lift C (h i))
    (by simp only [map_sum,lift_emb])]
  simp only [map_sum,transport]

theorem transport_mul_eq {x y z : F} {a b c : E}
    (hx : At C x a) (hy : At C y b) (hz : At C z c) (he : x*y=z) :
    transport C f hx*transport C f hy=transport C f hz := by
  rw [← transport_mul]
  exact transport_congr C f _ hz he

theorem transport_unit {x : F} {a : E} (hx : At C x a) (ha : a≠0) :
    IsUnit (transport C f hx) := by
  apply IsUnit.map f
  exact C.unit _ (by rw [lift_mark]; exact ha)

theorem regular_nonzero {x : F} {a : E} (hx : At C x a) (ha : a≠0) : x≠0 := by
  intro hz
  have hr : lift C hx=0 := zero_lift C ((lift_emb C hx).trans hz)
  exact ha (by rw [← lift_mark C hx,hr,map_zero])

/-- The inverse has to be justified by a unit in the regular ring.
Its target is determined by a genuine inverse equation in `S`. -/
theorem transport_inv_eq {x : F} {a : E} (hx : At C x a) (ha : a≠0)
    (y : S) (hy : transport C f hx*y=1) :
    transport C f (inv C hx ha)=y := by
  apply (transport_unit C f hx ha).mul_left_cancel
  rw [hy]
  have h := transport_mul_eq C f hx (inv C hx ha) (one C)
    (mul_inv_cancel₀ (regular_nonzero C hx ha))
  simpa only [transport_one] using h

end
end Brent.Paper2.Nonlinear.ModularRegularAt
