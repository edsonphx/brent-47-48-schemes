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

theorem binary_slice_1_0 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 0) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 0) b c := by
  cases p <;> decide +kernel

theorem binary_slice_1_1 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 1) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 1) b c := by
  cases p <;> decide +kernel

theorem binary_slice_1_2 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 2) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 2) b c := by
  cases p <;> decide +kernel

theorem binary_slice_1_3 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (1, 3) b c =
      matrixMultiplicationEntry (ZMod 2) (1, 3) b c := by
  cases p <;> decide +kernel
end Brent.Paper2
