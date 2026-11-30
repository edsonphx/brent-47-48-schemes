import Brent.Paper2.PrimeImages

/-! The strict-image argument in the manuscript: the divisor image
is dominant on B, and a receiver minor separates it from C.
The specialization map is on source coordinate rings; it need not
be a morphism from the entire absolute C to B. -/
namespace Brent.Paper2.Geometry.Specialization

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [IsDomain B] [IsDomain C]

theorem ker_le_of_dominant_divisor
    (fB : A →+* B) (fC : A →+* C) (r : C →+* D) (j : B →+* D)
    (hj : Function.Injective j) (h : r.comp fC=j.comp fB) :
    RingHom.ker fC ≤ RingHom.ker fB := by
  intro x hx
  change fC x=0 at hx
  change fB x=0
  apply hj
  have hh := DFunLike.congr_fun h x
  change r (fC x)=j (fB x) at hh
  rw [hx,map_zero] at hh
  rw [← hh,map_zero]

theorem strict_primes_of_dominant_divisor
    (fB : A →+* B) (fC : A →+* C) (r : C →+* D) (j : B →+* D)
    (hj : Function.Injective j) (h : r.comp fC=j.comp fB)
    (w : A) (hB : fB w=0) (hC : fC w≠0) :
    imagePrimeC fC < imagePrimeB fB :=
  strict_image_primes fB fC (ker_le_of_dominant_divisor fB fC r j hj h) w hB hC

/-- A unit multiple of a nonzero Schur normal is nonzero. This is
the actual kind of witness needed for the receiver order-five minor. -/
theorem minor_nonzero (h m : C) (u : Cˣ) (hn : h≠0)
    (hm : m=(u : C)*h) : m≠0 := by
  rw [hm]
  exact mul_ne_zero (Units.ne_zero u) hn

end Brent.Paper2.Geometry.Specialization
