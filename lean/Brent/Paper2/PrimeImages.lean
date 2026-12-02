import Brent.Formal.PowerSeriesDimension
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-! The strict inclusion B ⊊ C is represented contravariantly by prime
kernels P_C < P_B. The dimension proof appends one prime to a chain,
rather than inferring a dimension from two tangent spaces. -/
namespace Brent.Paper2.Geometry

section PrimeImages
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [IsDomain B] [IsDomain C]

def imagePrimeB (f : A →+* B) : PrimeSpectrum A :=
  ⟨RingHom.ker f,RingHom.ker_isPrime f⟩

def imagePrimeC (f : A →+* C) : PrimeSpectrum A :=
  ⟨RingHom.ker f,RingHom.ker_isPrime f⟩

theorem strict_image_primes (fB : A →+* B) (fC : A →+* C)
    (hdom : RingHom.ker fC ≤ RingHom.ker fB)
    (w : A) (hB : fB w = 0) (hC : fC w ≠ 0) :
    imagePrimeC fC < imagePrimeB fB := by
  refine lt_of_le_of_ne hdom ?_
  intro heq
  have hm : w ∈ RingHom.ker fB := hB
  have hc : w ∈ RingHom.ker fC := by
    change w ∈ (imagePrimeC fC).asIdeal
    rw [heq]
    exact hm
  exact hC hc

end PrimeImages

section Chains
variable {A : Type*} [CommRing A]

theorem dim_ge_of_strict_below_chain (P : PrimeSpectrum A)
    (c : LTSeries (PrimeSpectrum A)) (hP : P < c.head) :
    ((c.length+1 : Nat) : WithBot ℕ∞) ≤ ringKrullDim A := by
  have h := Order.LTSeries.length_le_krullDim (c.cons P hP)
  rw [RelSeries.cons_length] at h
  exact h

/-- Pull a prime chain back from the coordinate ring of B and prepend
the prime of C. Surjectivity represents the closed immersion of B. -/
theorem dimension_of_strict_image {B : Type*} [CommRing B] [IsDomain B]
    (f : A →+* B) (hf : Function.Surjective f)
    (P : PrimeSpectrum A) (hP : P.asIdeal < RingHom.ker f)
    (c : LTSeries (PrimeSpectrum B)) (hc : c.head.asIdeal = ⊥) :
    ((c.length+1 : Nat) : WithBot ℕ∞) ≤ ringKrullDim A := by
  have hmono : StrictMono (PrimeSpectrum.comap f) :=
    Monotone.strictMono_of_injective (fun a b h => Ideal.comap_mono h)
      (PrimeSpectrum.comap_injective_of_surjective f hf)
  let c' := c.map (PrimeSpectrum.comap f) hmono
  have hh : c'.head.asIdeal = RingHom.ker f := by
    simp only [c',LTSeries.head_map,PrimeSpectrum.comap_asIdeal,hc]
    rfl
  have hlt : P < c'.head := by
    change P.asIdeal < c'.head.asIdeal
    rwa [hh]
  have h := dim_ge_of_strict_below_chain P c' hlt
  simpa only [c',LTSeries.map_length] using h

/-- A strict inclusion of prime images increases any finite lower
bound on the smaller image dimension. The chosen chain may begin at
any prime of the image ring. -/
theorem dimension_succ_of_strict_image {B C : Type*}
    [CommRing B] [CommRing C] [IsDomain B] [IsDomain C]
    (fB : A →+* B) (hfB : Function.Surjective fB)
    (fC : A →+* C) (hdom : RingHom.ker fC ≤ RingHom.ker fB)
    (w : A) (hwB : fB w=0) (hwC : fC w≠0)
    (n : Nat) (hn : (n : WithBot ℕ∞) ≤ ringKrullDim B) :
    ((n+1 : Nat) : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨c,hc⟩ := Order.le_krullDim_iff.mp hn
  have hm : StrictMono (PrimeSpectrum.comap fB) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
      (PrimeSpectrum.comap_injective_of_surjective fB hfB)
  let d := c.map (PrimeSpectrum.comap fB) hm
  have hk : imagePrimeB fB ≤ d.head := by
    change RingHom.ker fB ≤ d.head.asIdeal
    simp only [d,LTSeries.head_map,PrimeSpectrum.comap_asIdeal]
    intro x hx
    change fB x ∈ c.head.asIdeal
    rw [RingHom.mem_ker.mp hx]
    exact Ideal.zero_mem _
  have hs := strict_image_primes fB fC hdom w hwB hwC
  have h := dim_ge_of_strict_below_chain (imagePrimeC fC) d (hs.trans_le hk)
  simpa only [d,LTSeries.map_length,hc] using h

/-- The actual marked local ring requires the prime-chain certificates
after localization at the marked maximal ideal, not a chain in a remote
component that might disappear upon localization. -/
theorem core_nine_from_chain (P : PrimeSpectrum A) (c : LTSeries (PrimeSpectrum A))
    (hlen : c.length = 8) (hP : P < c.head) (hupper : ringKrullDim A ≤ 9) :
    ringKrullDim A = 9 := by
  apply le_antisymm hupper
  have h := dim_ge_of_strict_below_chain P c hP
  rw [hlen] at h
  exact h

end Chains
end Brent.Paper2.Geometry
