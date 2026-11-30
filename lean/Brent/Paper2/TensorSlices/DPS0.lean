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

theorem dps_slice_0_0 :
    ∀ b c : MatEntry, dps48Int.entry (0, 0) b c =
      16 * matrixMultiplicationEntry Int (0, 0) b c := by decide

theorem dps_slice_0_1 :
    ∀ b c : MatEntry, dps48Int.entry (0, 1) b c =
      16 * matrixMultiplicationEntry Int (0, 1) b c := by decide

theorem dps_slice_0_2 :
    ∀ b c : MatEntry, dps48Int.entry (0, 2) b c =
      16 * matrixMultiplicationEntry Int (0, 2) b c := by decide

theorem dps_slice_0_3 :
    ∀ b c : MatEntry, dps48Int.entry (0, 3) b c =
      16 * matrixMultiplicationEntry Int (0, 3) b c := by decide
end Brent.Paper2
