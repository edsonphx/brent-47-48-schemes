import Mathlib.Algebra.Algebra.Hom
import Mathlib.RingTheory.Ideal.Maps

/-! The prime ideal of a specified rational point. These definitions
are shared by affine images and ordered root covers. -/
namespace Brent.Paper2.Geometry.AffinePrimeImage

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

noncomputable def mark (ρ : A →ₐ[k] k) := RingHom.ker ρ.toRingHom

instance mark_prime (ρ : A →ₐ[k] k) : (mark ρ).IsPrime :=
  RingHom.ker_isPrime _

end Brent.Paper2.Geometry.AffinePrimeImage
