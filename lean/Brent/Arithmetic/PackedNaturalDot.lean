/-! Dot products of base-two-power digits, using only Lean's core library.
The recursion consumes the two packed numbers directly, so numerical checks
need no matrix types, finite sums, or repeated outer-array lookups. -/
namespace Brent.Arithmetic.PackedNaturalDot

def digit (width value index : Nat) : Nat :=
  (value >>> (width * index)) % (2 ^ width)

def dot (width : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, a, b =>
      digit width a 0 * digit width b 0 +
        dot width n (a >>> width) (b >>> width)

theorem digit_shift (width value index : Nat) :
    digit width (value >>> width) index = digit width value (index + 1) := by
  unfold digit
  rw [← Nat.shiftRight_add, Nat.mul_succ, Nat.add_comm width (width * index)]

theorem dot_eq_sum_range (width n a b : Nat) :
    dot width n a b =
      ((List.range n).map fun k => digit width a k * digit width b k).sum := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [dot, ih, List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map, Function.comp_def, digit_shift]

end Brent.Arithmetic.PackedNaturalDot
