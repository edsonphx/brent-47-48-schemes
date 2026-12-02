import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite expansion of an inhomogeneous left linear recurrence.
Multiplication is associative but is not assumed commutative. -/
namespace Brent.Algebra.LeftLinearRecurrence
open scoped BigOperators

variable {A : Type*} [Semiring A]

/-- The forcing convolution satisfies the same left recurrence. -/
theorem forcing_sum_succ (G dG : A) (B : Nat → A) (n : Nat) :
    (∑ i ∈ Finset.range (n + 1), G ^ ((n + 1) - 1 - i) * dG * B i) =
      dG * B n + G * ∑ i ∈ Finset.range n, G ^ (n - 1 - i) * dG * B i := by
  rw [Finset.sum_range_succ_comm]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  apply congrArg (fun x : A => dG * B n + x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hpos : 1 ≤ n - i :=
    Nat.succ_le_of_lt (Nat.sub_pos_of_lt (Finset.mem_range.mp hi))
  have hindex : n - 1 - i + 1 = n - i := by
    simpa only [Nat.sub_sub, Nat.add_comm 1 i] using Nat.sub_add_cancel hpos
  rw [← hindex, pow_succ']
  simp only [mul_assoc]

/-- Closed form for the given recurrence, with the factor order preserved. -/
theorem closed_form (G dG dR : A) (B D : Nat → A)
    (hzero : D 0 = dR)
    (hstep : ∀ n, D (n + 1) = dG * B n + G * D n) (n : Nat) :
    D n = G ^ n * dR +
      ∑ i ∈ Finset.range n, G ^ (n - 1 - i) * dG * B i := by
  induction n with
  | zero =>
      simpa only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, add_zero]
        using hzero
  | succ n ih =>
      rw [hstep n, ih, forcing_sum_succ]
      simp only [mul_add, pow_succ', mul_assoc]
      exact add_left_comm _ _ _

end Brent.Algebra.LeftLinearRecurrence
