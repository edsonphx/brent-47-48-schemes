import Brent.Paper2.Geometry.DPS48FinalComposition
import Brent.Paper2.Geometry.LocalDimensionTransfer

/-! A second composition route for the irreducible image at the
original marked point. The manuscript proves dimension of B at a
generic/relative anchor; it does NOT assert B is smooth at the
original mark. This lemma therefore needs the dimension of the
actual localized image quotient, not a full-rank formal
parameterization centered at that mark. -/
namespace Brent.Paper2.Geometry.LocalImageComposition
open Specialization

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
  [IsDomain B] [IsDomain C]

/-- A strict inclusion of prime images adds one to the local
dimension of the closed image. The chain need not start at zero. -/
theorem lower_of_image_dimension (fB : A →+* B)
    (hfB : Function.Surjective fB)
    (fC : A →+* C) (hdom : RingHom.ker fC ≤ RingHom.ker fB)
    (w : A) (hwB : fB w = 0) (hwC : fC w ≠ 0)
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

/-- Direct final composition in the original marked local ring,
without assuming regularity of B at the mark. -/
theorem dps48_dimension_of_local_images
    (fB : DPS48LocalRing →+* B) (hfB : Function.Surjective fB)
    (fC : DPS48LocalRing →+* C)
    (hdom : RingHom.ker fC ≤ RingHom.ker fB)
    (w : DPS48LocalRing) (hwB : fB w=0) (hwC : fC w≠0)
    (hn : 150 ≤ ringKrullDim B) :
    ringKrullDim DPS48LocalRing = 151 := by
  apply le_antisymm dps48_localDimension_le_151
  exact lower_of_image_dimension fB hfB fC hdom w hwB hwC 150 hn

/-- The normalized core version of the same argument, before
adding the 141 symmetry directions and sixth-line transport. -/
theorem normalized_core_lower
    (fB : A →+* B) (hfB : Function.Surjective fB)
    (fC : A →+* C)
    (hdom : RingHom.ker fC ≤ RingHom.ker fB)
    (w : A) (hwB : fB w=0) (hwC : fC w≠0)
    (hn : 8 ≤ ringKrullDim B) :
    9 ≤ ringKrullDim A :=
  lower_of_image_dimension fB hfB fC hdom w hwB hwC 8 hn

end Brent.Paper2.Geometry.LocalImageComposition
