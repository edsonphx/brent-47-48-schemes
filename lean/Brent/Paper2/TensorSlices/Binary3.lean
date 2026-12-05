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

theorem binary_slice_3_0 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 0) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 0) b c := by
  cases p <;> decide +kernel

theorem binary_slice_3_1 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 1) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 1) b c := by
  cases p <;> decide +kernel

theorem binary_slice_3_2 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 2) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 2) b c := by
  cases p <;> decide +kernel

theorem binary_slice_3_3 (p : BinaryPoint) :
    ∀ b c : MatEntry, (binary p).entry (3, 3) b c =
      matrixMultiplicationEntry (ZMod 2) (3, 3) b c := by
  cases p <;> decide +kernel
end Brent.Paper2
