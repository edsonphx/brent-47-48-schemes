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

theorem dps_slice_1_0 :
    ∀ b c : MatEntry, dps48Int.entry (1, 0) b c =
      16 * matrixMultiplicationEntry Int (1, 0) b c := by decide +kernel

theorem dps_slice_1_1 :
    ∀ b c : MatEntry, dps48Int.entry (1, 1) b c =
      16 * matrixMultiplicationEntry Int (1, 1) b c := by decide +kernel

theorem dps_slice_1_2 :
    ∀ b c : MatEntry, dps48Int.entry (1, 2) b c =
      16 * matrixMultiplicationEntry Int (1, 2) b c := by decide +kernel

theorem dps_slice_1_3 :
    ∀ b c : MatEntry, dps48Int.entry (1, 3) b c =
      16 * matrixMultiplicationEntry Int (1, 3) b c := by decide +kernel
end Brent.Paper2
