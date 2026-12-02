import Brent.Paper2.Geometry.RationalClosedPoint
import Brent.Paper2.PrimeImages
import Brent.Paper2.Geometry.RationalMark

/-! An affine irreducible image is represented by the kernel of a
map to a domain. Its coordinate ring is the quotient by that prime,
not the entire source domain. The rational mark and all inclusions
are transported to actual local rings by localization. -/
namespace Brent.Paper2.Geometry.AffinePrimeImage
open Geometry

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

noncomputable def imageMark (ρ : A →ₐ[k] k) (P : Ideal A)
    (hP : P ≤ mark ρ) : A ⧸ P →ₐ[k] k :=
  Ideal.Quotient.liftₐ P ρ (fun x hx => hP hx)

theorem imageMark_comap (ρ : A →ₐ[k] k) (P : Ideal A)
    (hP : P ≤ mark ρ) :
    mark ρ = Ideal.comap (Ideal.Quotient.mk P)
      (mark (imageMark ρ P hP)) := by
  ext x
  rfl

noncomputable abbrev LocalImage (ρ : A →ₐ[k] k) (P : Ideal A)
    (hP : P ≤ mark ρ) :=
  Localization.AtPrime (mark (imageMark ρ P hP))

noncomputable def localQuotient (ρ : A →ₐ[k] k) (P : Ideal A)
    (hP : P ≤ mark ρ) :
    Localization.AtPrime (mark ρ) →+* LocalImage ρ P hP :=
  Localization.localRingHom (mark ρ) (mark (imageMark ρ P hP))
    (Ideal.Quotient.mk P) (imageMark_comap ρ P hP)

theorem localQuotient_map (ρ : A →ₐ[k] k) (P : Ideal A)
    (hP : P ≤ mark ρ) (x : A) :
    localQuotient ρ P hP (algebraMap A (Localization.AtPrime (mark ρ)) x) =
      algebraMap (A ⧸ P) (LocalImage ρ P hP) (Ideal.Quotient.mk P x) :=
  Localization.localRingHom_to_map _ _ _ _ _

theorem localQuotient_surjective (ρ : A →ₐ[k] k) (P : Ideal A)
    (hP : P ≤ mark ρ) : Function.Surjective (localQuotient ρ P hP) := by
  intro x
  obtain ⟨⟨a,s⟩,rfl⟩ := IsLocalization.mk'_surjective
    (mark (imageMark ρ P hP)).primeCompl x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ P)
  have ht' : t ∈ (mark ρ).primeCompl := by
    change t ∉ mark ρ
    rw [imageMark_comap ρ P hP,Ideal.mem_comap,ht]
    exact s.2
  refine ⟨IsLocalization.mk' _ b ⟨t,ht'⟩,?_⟩
  unfold localQuotient
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext ht

theorem map_zero_iff (ρ : A →ₐ[k] k) (P : Ideal A) [P.IsPrime]
    (hP : P ≤ mark ρ) (x : A) :
    localQuotient ρ P hP (algebraMap A (Localization.AtPrime (mark ρ)) x)=0
      ↔ x ∈ P := by
  rw [localQuotient_map]
  have hinj : Function.Injective
      (algebraMap (A ⧸ P) (LocalImage ρ P hP)) :=
    IsLocalization.injective _
      (mark (imageMark ρ P hP)).primeCompl_le_nonZeroDivisors
  rw [← map_zero (algebraMap (A ⧸ P) (LocalImage ρ P hP)),
    hinj.eq_iff,Ideal.Quotient.eq_zero_iff_mem]

/-- Kernel inclusion survives localization, since every localized
element is a fraction with a denominator that stays a unit. -/
theorem local_kernel_le (ρ : A →ₐ[k] k) (P Q : Ideal A)
    [P.IsPrime] [Q.IsPrime] (hPQ : P ≤ Q) (hQ : Q ≤ mark ρ) :
    RingHom.ker (localQuotient ρ P (hPQ.trans hQ)) ≤
      RingHom.ker (localQuotient ρ Q hQ) := by
  intro x hx
  obtain ⟨⟨a,s⟩,rfl⟩ := IsLocalization.mk'_surjective (mark ρ).primeCompl x
  let f := localQuotient ρ P (hPQ.trans hQ)
  let g := localQuotient ρ Q hQ
  have hp := congrArg f (IsLocalization.mk'_spec (Localization.AtPrime (mark ρ)) a s)
  rw [map_mul] at hp
  change f (IsLocalization.mk' _ a s)=0 at hx
  rw [hx,zero_mul] at hp
  have ha : a ∈ P := (map_zero_iff ρ P (hPQ.trans hQ) a).mp hp.symm
  have hq := congrArg g (IsLocalization.mk'_spec (Localization.AtPrime (mark ρ)) a s)
  rw [map_mul, (map_zero_iff ρ Q hQ a).mpr (hPQ ha)] at hq
  have hu : IsUnit (g (algebraMap A (Localization.AtPrime (mark ρ)) s)) :=
    (IsLocalization.map_units (Localization.AtPrime (mark ρ)) s).map g
  change g (IsLocalization.mk' _ a s)=0
  exact (mul_eq_zero.mp hq).resolve_right hu.ne_zero

/-- The strict affine image inclusion and the global dimension
lower bound yield a prime chain of length n+1 in the original
marked local ring. No smoothness at the marked point is used. -/
theorem lower_at_mark [Algebra.FiniteType k A]
    (ρ : A →ₐ[k] k) (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) (hQ : Q ≤ mark ρ)
    (n : Nat) (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Q)) :
    ((n+1 : Nat) : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime (mark ρ)) := by
  obtain ⟨w,hwQ,hwP⟩ := SetLike.exists_of_lt hPQ
  have hn' : (n : WithBot ℕ∞) ≤ ringKrullDim (LocalImage ρ Q hQ) := by
    letI : (RingHom.ker (imageMark ρ Q hQ).toRingHom).IsPrime := RingHom.ker_isPrime _
    change (n : WithBot ℕ∞) ≤
      ringKrullDim (Localization.AtPrime (RingHom.ker (imageMark ρ Q hQ).toRingHom))
    rw [RationalClosedPoint.local_eq_global (imageMark ρ Q hQ)]
    exact hn
  exact dimension_succ_of_strict_image
    (localQuotient ρ Q hQ) (localQuotient_surjective ρ Q hQ)
    (localQuotient ρ P (hPQ.le.trans hQ))
    (local_kernel_le ρ P Q hPQ.le hQ)
    (algebraMap A (Localization.AtPrime (mark ρ)) w)
    ((map_zero_iff ρ Q hQ w).mpr hwQ)
    (fun h => hwP ((map_zero_iff ρ P (hPQ.le.trans hQ) w).mp h))
    n hn'

/-- The strict image inclusion raises dimension in the smaller
coordinate ring A/P itself. In particular this bound does not just
concern the large ambient aggregate affine space. -/
theorem quotient_dimension_succ
    (P Q : Ideal A) [P.IsPrime] [Q.IsPrime] (hPQ : P < Q)
    (n : Nat) (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Q)) :
    ((n+1 : Nat) : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P) := by
  let f : A ⧸ P →+* A ⧸ Q := Ideal.Quotient.factor hPQ.le
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk P a,rfl⟩
  obtain ⟨a,haQ,haP⟩ := SetLike.exists_of_lt hPQ
  let w : A ⧸ P := Ideal.Quotient.mk P a
  have hB : f w=0 := Ideal.Quotient.eq_zero_iff_mem.mpr haQ
  have hC : RingHom.id (A ⧸ P) w≠0 := by
    intro hz
    exact haP (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  exact dimension_succ_of_strict_image f hf
    (RingHom.id (A ⧸ P)) (by
      intro x hx
      change x=0 at hx
      change f x=0
      rw [hx,map_zero]) w hB hC n hn

/-- Local dimension of the larger irreducible image C at the
original mark. No smoothness of B or C at that mark is needed. -/
theorem local_image_dimension_succ [Algebra.FiniteType k A]
    (ρ : A →ₐ[k] k) (P Q : Ideal A) [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) (hQ : Q ≤ mark ρ)
    (n : Nat) (hn : (n : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ Q)) :
    ((n+1 : Nat) : WithBot ℕ∞) ≤
      ringKrullDim (LocalImage ρ P (hPQ.le.trans hQ)) := by
  letI : (RingHom.ker (imageMark ρ P (hPQ.le.trans hQ)).toRingHom).IsPrime :=
    RingHom.ker_isPrime _
  change ((n+1 : Nat) : WithBot ℕ∞) ≤ ringKrullDim
    (Localization.AtPrime (RingHom.ker (imageMark ρ P (hPQ.le.trans hQ)).toRingHom))
  rw [RationalClosedPoint.local_eq_global (imageMark ρ P (hPQ.le.trans hQ))]
  exact quotient_dimension_succ P Q hPQ n hn

end Brent.Paper2.Geometry.AffinePrimeImage
