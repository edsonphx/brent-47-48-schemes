import Brent.Paper2.RestrictedTangents.External.PackedLinear
import Brent.Paper2.RestrictedTangents.External.QuarterBasis
import Brent.Paper2.RestrictedTangents.External.TwoBasis

/-! Four independent coefficient directions whose expansions vanish
on all external terms. Together with a rank-51 quartet, these
establish equality of projection kernels in the 55-dimensional
coefficient space. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent.PackedRank
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def externalMask : Nat := 0xffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffffffffffffffffffffffff000000000000ffffffffffff000000000000ffffffffffffffffffffffff000000000000000000000000ffffffffffff000000000000ffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffffffffffff000000000000ffffffffffffffffffffffff000000000000ffffffffffffffffffffffff000000000000ffffffffffff000000000000ffffffffffff000000000000ffffffffffffffffffffffff000000000000ffffffffffffffffffffffff000000000000ffffffffffffffffffffffffffffffffffffffffffffffff000000000000ffffffffffffffffffffffffffffffffffff

theorem externalMask_binding :
    ∀ x : Fin 2304, coordinateTerm x ∈ externalTerms →
      externalMask.testBit x.val = true := by
  decide +kernel

namespace QuarterCore

def coefficients : Fin 4 → Fin 55 → Fin 3 := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 0, 1, 2, 1, 2, 1, 0, 0, 0, 2, 1, 2, 1, 0, 0, 2, 2, 0, 0, 2, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 0, 1, 2, 1, 2, 0, 0, 2, 2, 2, 2, 0, 0, 2, 1, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 2, 1, 2, 1, 2, 0, 0, 0, 1, 2, 1, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0, 0, 1, 1]
]

def pivots : Fin 4 → Fin 55 := ![0, 50, 52, 54]

def directions (j : Fin 4) (i : Fin 55) : F3 := (coefficients j i).val

theorem independent : LinearIndependent F3 directions := by
  apply Brent.linearIndependent_of_pivots directions pivots
  · decide +kernel
  · decide +kernel

theorem validBasis : ∀ i, (QuarterBasis.vector i).Valid := by
  decide +kernel

theorem zeroMask :
    ∀ j, supportMask (combination QuarterBasis.vector (coefficients j)) &&&
      externalMask = 0 := by
  decide +kernel

theorem zero_external (j : Fin 4) (x : Fin 2304)
    (hx : coordinateTerm x ∈ externalTerms) :
    expand QuarterBasis.vector (directions j) x = 0 :=
  expansion_zero_of_mask QuarterBasis.vector (coefficients j) validBasis
    externalMask (zeroMask j) x (externalMask_binding x hx)

theorem external_rank_le :
    (projection QuarterBasis.vector externalTerms).rank ≤ 51 :=
  projection_rank_le_51 QuarterBasis.vector externalTerms directions independent zero_external

end QuarterCore

namespace TwoCore

def coefficients : Fin 4 → Fin 55 → Fin 3 := ![
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 0, 2, 2, 2, 1, 2, 0, 0, 1, 1, 2, 1, 2, 0, 2, 2, 1, 0, 0, 2, 1, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 2, 0, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 1, 1, 0, 1, 2, 1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 1, 2, 1, 0, 1, 0, 1, 2, 2, 2, 0, 2, 1, 0, 1]
]

def pivots : Fin 4 → Fin 55 := ![0, 50, 53, 54]

def directions (j : Fin 4) (i : Fin 55) : F3 := (coefficients j i).val

theorem independent : LinearIndependent F3 directions := by
  apply Brent.linearIndependent_of_pivots directions pivots
  · decide +kernel
  · decide +kernel

theorem validBasis : ∀ i, (TwoBasis.vector i).Valid := by
  decide +kernel

theorem zeroMask :
    ∀ j, supportMask (combination TwoBasis.vector (coefficients j)) &&&
      externalMask = 0 := by
  decide +kernel

theorem zero_external (j : Fin 4) (x : Fin 2304)
    (hx : coordinateTerm x ∈ externalTerms) :
    expand TwoBasis.vector (directions j) x = 0 :=
  expansion_zero_of_mask TwoBasis.vector (coefficients j) validBasis
    externalMask (zeroMask j) x (externalMask_binding x hx)

theorem external_rank_le :
    (projection TwoBasis.vector externalTerms).rank ≤ 51 :=
  projection_rank_le_51 TwoBasis.vector externalTerms directions independent zero_external

end TwoCore

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.QuarterCore.external_rank_le
#print axioms Brent.Paper2.RestrictedTangents.External.TwoCore.external_rank_le
