import Brent.Paper2.BinaryOrbit.RankFingerprint.AT47
import Brent.Paper2.BinaryOrbit.RankFingerprint.KM47
import Brent.Paper2.BinaryOrbit.RankFingerprint.C3
import Brent.Paper2.BinaryOrbit.RankFingerprint.C4
import Brent.Paper2.BinaryOrbit.RankFingerprint.C5
import Brent.Paper2.BinaryOrbit.RankFingerprint.Gamma47B
namespace Brent.Paper2.BinaryOrbit
open Brent.Paper2.BinaryScheme
open scoped BigOperators

theorem cardTable_checked (p : BinaryPoint) (s : Term47) (m : Fin 3) :
    imageCard (cyclicFactor p s m) = cardTable p s m := by
  cases p
  · exact cardTable_at47 s m
  · exact cardTable_km47 s m
  · exact cardTable_c3 s m
  · exact cardTable_c4 s m
  · exact cardTable_c5 s m
  · exact cardTable_gamma47B s m

theorem rankCode_computed {K : Type*} [Field K] (f : ZMod 2 →+* K)
    (p : BinaryPoint) (s : Term47) :
    rankCode (cyclicOver f p) s = computedCode p s := by
  unfold rankCode computedCode cyclicOver
  apply Finset.sum_congr rfl
  intro m _
  rw [rank_map_field f,← imageCard_eq,cardTable_checked]

theorem rankCount_computed {K : Type*} [Field K] (f : ZMod 2 →+* K)
    (p : BinaryPoint) (c : Nat) :
    rankCount (cyclicOver f p) c = computedCount p c := by
  unfold rankCount computedCount
  simp only [rankCode_computed]

theorem rankProfile_binary {K : Type*} [Field K] (f : ZMod 2 →+* K)
    (p : BinaryPoint) : rankProfile (cyclicOver f p) = expectedProfile p := by
  simp only [rankProfile,rankCount_computed]
  cases p <;> decide +kernel

private theorem profile_injective_on_reps :
    ∀ p q : BinaryPoint, p ≠ .gamma47B → q ≠ .gamma47B →
      expectedProfile p = expectedProfile q → p = q := by decide +kernel

theorem binary_pairwise_inequivalent {K : Type*} [Field K]
    (f : ZMod 2 →+* K) (p q : BinaryPoint)
    (hp : p ≠ .gamma47B) (hq : q ≠ .gamma47B) (hne : p ≠ q) :
    ¬ RankRel (cyclicOf (binaryOver f p)) (cyclicOf (binaryOver f q)) := by
  intro h
  rw [cyclicOf_binaryOver,cyclicOf_binaryOver] at h
  have he := rankProfile_invariant h
  rw [rankProfile_binary,rankProfile_binary] at he
  exact hne (profile_injective_on_reps p q hp hq he.symm)

theorem binary_no_factorMoves {K : Type*} [Field K]
    (f : ZMod 2 →+* K) (p q : BinaryPoint)
    (hp : p ≠ .gamma47B) (hq : q ≠ .gamma47B) (hne : p ≠ q) :
    ¬ FactorMoves (cyclicOf (binaryOver f p)) (cyclicOf (binaryOver f q)) :=
  fun h => binary_pairwise_inequivalent f p q hp hq hne (factorMoves_rankRel h)

end Brent.Paper2.BinaryOrbit
