import Brent.Paper2.Geometry.FormalFamilyChain
import Brent.Paper2.Geometry.Specialization
import Brent.Paper2.Main

/-! Direct final composition on the original marked local ring.
The rank-150 compatible formal family and the rank-increasing
transverse arc are the remaining geometric data. The specialization
is a comparison in a common domain, not a map between unrelated
germs. This file does not assert those data have been constructed. -/
namespace Brent.Paper2.Geometry.DPS48FinalComposition
open Brent.Formal MvPowerSeries Geometry Specialization

abbrev B := MvPowerSeries (Fin 150) Rat

theorem dimension_of_family_and_arc
    {C D : Type} [CommRing C] [IsDomain C] [CommRing D]
    (b : DPS48LocalRing →+* B) (a : DPS48LocalRing →+* C)
    (z : Fin 150 → DPS48LocalRing)
    (h0 : ∀ i, constantCoeff (b (z i))=0)
    (hJ : IsUnit (linPart (fun i => b (z i))))
    (r : C →+* D) (j : B →+* D)
    (hj : Function.Injective j) (hcompat : r.comp a=j.comp b)
    (w : DPS48LocalRing) (hb : b w=0) (ha : a w≠0) :
    ringKrullDim DPS48LocalRing=151 := by
  obtain ⟨c,hlen,hhead⟩ := FormalFamilyChain.exists_chain 150 b z h0 hJ
  have hs := strict_primes_of_dominant_divisor b a r j hj hcompat w hb ha
  have hB : imagePrimeB b=c.head := by
    apply PrimeSpectrum.ext
    exact hhead.symm
  rw [hB] at hs
  apply le_antisymm dps48_localDimension_le_151
  have h := dim_ge_of_strict_below_chain (imagePrimeC a) c hs
  rw [hlen] at h
  exact h

theorem rank_of_family_and_arc
    {C D : Type} [CommRing C] [IsDomain C] [CommRing D]
    (b : DPS48LocalRing →+* B) (a : DPS48LocalRing →+* C)
    (z : Fin 150 → DPS48LocalRing)
    (h0 : ∀ i, constantCoeff (b (z i))=0)
    (hJ : IsUnit (linPart (fun i => b (z i))))
    (r : C →+* D) (j : B →+* D)
    (hj : Function.Injective j) (hcompat : r.comp a=j.comp b)
    (w : DPS48LocalRing) (hb : b w=0) (ha : a w≠0) :
    Module.finrank Rat (Submodule.span Rat (Set.range
      (fun x : V48 => fun e : E48 =>
        (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2)))=2153 := by
  apply dps48_rank_of_dimension
  rw [dimension_of_family_and_arc b a z h0 hJ r j hj hcompat w hb ha]

end Brent.Paper2.Geometry.DPS48FinalComposition
