import Brent.Paper2.Data
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Kernel reductions of the actual finite tensor identities. Split by the
first coordinate so each declaration has an independent verification unit.
No native_decide or external correctness axiom is used. -/
namespace Brent.Paper2
open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem int_target_map {K : Type*} [CommRing K] (a b c : MatEntry) :
    (matrixMultiplicationEntry Int a b c : K) = matrixMultiplicationEntry K a b c := by
  unfold matrixMultiplicationEntry
  split_ifs <;> simp

private theorem binary_slice_0_0 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (0, 0) b c =
      matrixMultiplicationEntry (ZMod 2) (0, 0) b c := by
  cases p <;> decide

private theorem dps_slice_0_0 :
    ∀ b c : MatEntry, dps48Int.entry (0, 0) b c =
      16 * matrixMultiplicationEntry Int (0, 0) b c := by decide

private theorem binary_slice_0_1 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (0, 1) b c =
      matrixMultiplicationEntry (ZMod 2) (0, 1) b c := by
  cases p <;> decide

private theorem dps_slice_0_1 :
    ∀ b c : MatEntry, dps48Int.entry (0, 1) b c =
      16 * matrixMultiplicationEntry Int (0, 1) b c := by decide

private theorem binary_slice_0_2 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (0, 2) b c =
      matrixMultiplicationEntry (ZMod 2) (0, 2) b c := by
  cases p <;> decide

private theorem dps_slice_0_2 :
    ∀ b c : MatEntry, dps48Int.entry (0, 2) b c =
      16 * matrixMultiplicationEntry Int (0, 2) b c := by decide

private theorem binary_slice_0_3 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (0, 3) b c =
      matrixMultiplicationEntry (ZMod 2) (0, 3) b c := by
  cases p <;> decide

private theorem dps_slice_0_3 :
    ∀ b c : MatEntry, dps48Int.entry (0, 3) b c =
      16 * matrixMultiplicationEntry Int (0, 3) b c := by decide

private theorem binary_slice_1_0 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 0) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 0) b c := by
  cases p <;> decide

private theorem dps_slice_1_0 :
    ∀ b c : MatEntry, dps48Int.entry (1, 0) b c =
      16 * matrixMultiplicationEntry Int (1, 0) b c := by decide

private theorem binary_slice_1_1 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 1) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 1) b c := by
  cases p <;> decide

private theorem dps_slice_1_1 :
    ∀ b c : MatEntry, dps48Int.entry (1, 1) b c =
      16 * matrixMultiplicationEntry Int (1, 1) b c := by decide

private theorem binary_slice_1_2 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 2) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 2) b c := by
  cases p <;> decide

private theorem dps_slice_1_2 :
    ∀ b c : MatEntry, dps48Int.entry (1, 2) b c =
      16 * matrixMultiplicationEntry Int (1, 2) b c := by decide

private theorem binary_slice_1_3 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 3) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 3) b c := by
  cases p <;> decide

private theorem dps_slice_1_3 :
    ∀ b c : MatEntry, dps48Int.entry (1, 3) b c =
      16 * matrixMultiplicationEntry Int (1, 3) b c := by decide

private theorem binary_slice_2_0 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (2, 0) b c =
      matrixMultiplicationEntry (ZMod 2) (2, 0) b c := by
  cases p <;> decide

private theorem dps_slice_2_0 :
    ∀ b c : MatEntry, dps48Int.entry (2, 0) b c =
      16 * matrixMultiplicationEntry Int (2, 0) b c := by decide

private theorem binary_slice_2_1 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (2, 1) b c =
      matrixMultiplicationEntry (ZMod 2) (2, 1) b c := by
  cases p <;> decide

private theorem dps_slice_2_1 :
    ∀ b c : MatEntry, dps48Int.entry (2, 1) b c =
      16 * matrixMultiplicationEntry Int (2, 1) b c := by decide

private theorem binary_slice_2_2 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (2, 2) b c =
      matrixMultiplicationEntry (ZMod 2) (2, 2) b c := by
  cases p <;> decide

private theorem dps_slice_2_2 :
    ∀ b c : MatEntry, dps48Int.entry (2, 2) b c =
      16 * matrixMultiplicationEntry Int (2, 2) b c := by decide

private theorem binary_slice_2_3 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (2, 3) b c =
      matrixMultiplicationEntry (ZMod 2) (2, 3) b c := by
  cases p <;> decide

private theorem dps_slice_2_3 :
    ∀ b c : MatEntry, dps48Int.entry (2, 3) b c =
      16 * matrixMultiplicationEntry Int (2, 3) b c := by decide

private theorem binary_slice_3_0 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 0) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 0) b c := by
  cases p <;> decide

private theorem dps_slice_3_0 :
    ∀ b c : MatEntry, dps48Int.entry (3, 0) b c =
      16 * matrixMultiplicationEntry Int (3, 0) b c := by decide

private theorem binary_slice_3_1 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 1) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 1) b c := by
  cases p <;> decide

private theorem dps_slice_3_1 :
    ∀ b c : MatEntry, dps48Int.entry (3, 1) b c =
      16 * matrixMultiplicationEntry Int (3, 1) b c := by decide

private theorem binary_slice_3_2 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 2) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 2) b c := by
  cases p <;> decide

private theorem dps_slice_3_2 :
    ∀ b c : MatEntry, dps48Int.entry (3, 2) b c =
      16 * matrixMultiplicationEntry Int (3, 2) b c := by decide

private theorem binary_slice_3_3 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 3) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 3) b c := by
  cases p <;> decide

private theorem dps_slice_3_3 :
    ∀ b c : MatEntry, dps48Int.entry (3, 3) b c =
      16 * matrixMultiplicationEntry Int (3, 3) b c := by decide

theorem binary_solves (p : BinaryPoint) : (binary p).Solves := by
  intro a b c
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> first
  | exact binary_slice_0_0 p b c
  | exact binary_slice_0_1 p b c
  | exact binary_slice_0_2 p b c
  | exact binary_slice_0_3 p b c
  | exact binary_slice_1_0 p b c
  | exact binary_slice_1_1 p b c
  | exact binary_slice_1_2 p b c
  | exact binary_slice_1_3 p b c
  | exact binary_slice_2_0 p b c
  | exact binary_slice_2_1 p b c
  | exact binary_slice_2_2 p b c
  | exact binary_slice_2_3 p b c
  | exact binary_slice_3_0 p b c
  | exact binary_slice_3_1 p b c
  | exact binary_slice_3_2 p b c
  | exact binary_slice_3_3 p b c

theorem dps48Int_scaled_solves (a b c : MatEntry) :
    dps48Int.entry a b c = 16 * matrixMultiplicationEntry Int a b c := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> first
  | exact dps_slice_0_0 b c
  | exact dps_slice_0_1 b c
  | exact dps_slice_0_2 b c
  | exact dps_slice_0_3 b c
  | exact dps_slice_1_0 b c
  | exact dps_slice_1_1 b c
  | exact dps_slice_1_2 b c
  | exact dps_slice_1_3 b c
  | exact dps_slice_2_0 b c
  | exact dps_slice_2_1 b c
  | exact dps_slice_2_2 b c
  | exact dps_slice_2_3 b c
  | exact dps_slice_3_0 b c
  | exact dps_slice_3_1 b c
  | exact dps_slice_3_2 b c
  | exact dps_slice_3_3 b c

theorem dps48_solves (K : Type*) [Field K] (h16 : (16 : K) ≠ 0) :
    (dps48 K).Solves := by
  intro a b c
  have h := congrArg (fun z : Int => (z : K)) (dps48Int_scaled_solves a b c)
  push_cast at h
  simp only [Decomposition.entry, Int.cast_sum, Int.cast_mul, int_target_map] at h
  unfold dps48 Decomposition.entry
  simp only [mul_div_assoc, ← Finset.sum_div]
  rw [h]
  field_simp

theorem dps48_rat_solves : (dps48 Rat).Solves := dps48_solves Rat (by decide)

theorem dps48_mod3_solves : (dps48 (ZMod 3)).Solves := dps48_solves (ZMod 3) (by decide)

noncomputable abbrev DPS48LocalRing := PointLocalRing (dps48 Rat) dps48_rat_solves

noncomputable abbrev BinaryLocalRing (p : BinaryPoint) := PointLocalRing (binary p) (binary_solves p)

end Brent.Paper2
