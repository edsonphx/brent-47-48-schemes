import Brent.Paper2.TensorSlices.DPSFactors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Kernel reductions of the original ordered integral tensor, using
the equality-certified short factor rows to avoid repeated archive lookup. -/
namespace Brent.Paper2
open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem dps_slice_0_0 :
    ∀ b c : MatEntry, dps48Int.entry (0, 0) b c =
      16 * matrixMultiplicationEntry Int (0, 0) b c := by
  have h : ∀ b c : MatEntry,
      (∑ s : Term48, dps48URows (0, 0) s * dps48VRows b s *
        dps48WRows c s) = 16 * matrixMultiplicationEntry Int (0, 0) b c := by
    intro b
    rcases b with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [Decomposition.entry, dps48_u_rows, dps48_v_rows, dps48_w_rows] using h

theorem dps_slice_0_1 :
    ∀ b c : MatEntry, dps48Int.entry (0, 1) b c =
      16 * matrixMultiplicationEntry Int (0, 1) b c := by
  have h : ∀ b c : MatEntry,
      (∑ s : Term48, dps48URows (0, 1) s * dps48VRows b s *
        dps48WRows c s) = 16 * matrixMultiplicationEntry Int (0, 1) b c := by
    intro b
    rcases b with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [Decomposition.entry, dps48_u_rows, dps48_v_rows, dps48_w_rows] using h

theorem dps_slice_0_2 :
    ∀ b c : MatEntry, dps48Int.entry (0, 2) b c =
      16 * matrixMultiplicationEntry Int (0, 2) b c := by
  have h : ∀ b c : MatEntry,
      (∑ s : Term48, dps48URows (0, 2) s * dps48VRows b s *
        dps48WRows c s) = 16 * matrixMultiplicationEntry Int (0, 2) b c := by
    intro b
    rcases b with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [Decomposition.entry, dps48_u_rows, dps48_v_rows, dps48_w_rows] using h

theorem dps_slice_0_3 :
    ∀ b c : MatEntry, dps48Int.entry (0, 3) b c =
      16 * matrixMultiplicationEntry Int (0, 3) b c := by
  have h : ∀ b c : MatEntry,
      (∑ s : Term48, dps48URows (0, 3) s * dps48VRows b s *
        dps48WRows c s) = 16 * matrixMultiplicationEntry Int (0, 3) b c := by
    intro b
    rcases b with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [Decomposition.entry, dps48_u_rows, dps48_v_rows, dps48_w_rows] using h

end Brent.Paper2
