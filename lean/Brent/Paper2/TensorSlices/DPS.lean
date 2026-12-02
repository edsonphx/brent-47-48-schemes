import Brent.Paper2.TensorSlices.DPS0
import Brent.Paper2.TensorSlices.DPS1
import Brent.Paper2.TensorSlices.DPS2
import Brent.Paper2.TensorSlices.DPS3
import Mathlib.Algebra.Field.ZMod

namespace Brent.Paper2
open scoped BigOperators

private theorem int_target_map {K : Type*} [CommRing K] (a b c : MatEntry) :
    (matrixMultiplicationEntry Int a b c : K) = matrixMultiplicationEntry K a b c := by
  unfold matrixMultiplicationEntry
  split_ifs <;> simp

set_option maxRecDepth 10000 in
theorem dps48Int_scaled_solves (a b c : MatEntry) :
    dps48Int.entry a b c = 16 * matrixMultiplicationEntry Int a b c := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j
  · exact dps_slice_0_0 b c
  · exact dps_slice_0_1 b c
  · exact dps_slice_0_2 b c
  · exact dps_slice_0_3 b c
  · exact dps_slice_1_0 b c
  · exact dps_slice_1_1 b c
  · exact dps_slice_1_2 b c
  · exact dps_slice_1_3 b c
  · exact dps_slice_2_0 b c
  · exact dps_slice_2_1 b c
  · exact dps_slice_2_2 b c
  · exact dps_slice_2_3 b c
  · exact dps_slice_3_0 b c
  · exact dps_slice_3_1 b c
  · exact dps_slice_3_2 b c
  · exact dps_slice_3_3 b c

theorem dps48_solves (K : Type*) [Field K] (h16 : (16 : K) ≠ 0) :
    (dps48 K).Solves := by
  intro a b c
  have h := congrArg (fun z : Int => (z : K)) (dps48Int_scaled_solves a b c)
  push_cast at h
  simp only [Decomposition.entry, Int.cast_sum, Int.cast_mul, int_target_map] at h
  simp only [dps48, Decomposition.entry, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  rw [h, mul_comm (16 : K), mul_assoc, mul_inv_cancel₀ h16, mul_one]

theorem dps48_rat_solves : (dps48 Rat).Solves := dps48_solves Rat (by decide)

theorem dps48_mod3_solves : (dps48 (ZMod 3)).Solves := dps48_solves (ZMod 3) (by decide)

noncomputable abbrev DPS48LocalRing := PointLocalRing (dps48 Rat) dps48_rat_solves


end Brent.Paper2
