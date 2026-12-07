import Brent.Paper2.Geometry.LocalArc
import Brent.Paper2.Geometry.FullRankFamily
import Brent.Paper2.RationalUpper

/-! Local prime-chain composition at the original DPS48 ring.
The chain and maps are local, not merely affine-global. This is
the direct 150+1 route from the manuscript's ambient transfer
lemma, independent of a numerical tangent lower bound. -/
namespace Brent.Paper2.Geometry.LocalDimensionTransfer
open Geometry Specialization

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  [IsDomain B] [IsDomain C]

theorem lower_of_transverse_specialization
    (fB : A →+* B) (hfB : Function.Surjective fB)
    (fC : A →+* C) (r : C →+* D) (j : B →+* D)
    (hj : Function.Injective j) (hs : r.comp fC=j.comp fB)
    (w : A) (hwB : fB w=0) (hwC : fC w≠0)
    (c : LTSeries (PrimeSpectrum B)) (hc : c.head.asIdeal=⊥) :
    ((c.length+1 : Nat) : WithBot ℕ∞)≤ringKrullDim A := by
  have hstrict := strict_primes_of_dominant_divisor fB fC r j hj hs w hwB hwC
  exact dimension_of_strict_image fB hfB (imagePrimeC fC) hstrict c hc

theorem dps48_of_local_chain
    (P : PrimeSpectrum DPS48LocalRing)
    (c : LTSeries (PrimeSpectrum DPS48LocalRing))
    (hP : P<c.head) (hlen : c.length=150) :
    ringKrullDim DPS48LocalRing=151 := by
  apply le_antisymm dps48_localDimension_le_151
  have h := dim_ge_of_strict_below_chain P c hP
  rw [hlen] at h
  exact h

end Brent.Paper2.Geometry.LocalDimensionTransfer
