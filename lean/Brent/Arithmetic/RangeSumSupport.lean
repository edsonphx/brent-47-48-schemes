/-! Exact reduction of finite natural sums whose initial segment vanishes. -/
namespace Brent.Arithmetic.RangeSumSupport

theorem sum_range_eq_zero (f : Nat → Nat) (n : Nat) :
    (∀ k, k < n → f k = 0) → ((List.range n).map f).sum = 0 := by
  induction n with
  | zero =>
      intro _
      rfl
  | succ n ih =>
      intro h
      have hz : f n = 0 := h n (Nat.lt_succ_self n)
      rw [List.range_succ, List.map_append, List.sum_append]
      rw [ih (fun k hk => h k (Nat.lt_trans hk (Nat.lt_succ_self n)))]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hz, Nat.zero_add, Nat.add_zero]

theorem sum_range_eq_tail (f : Nat → Nat) (start count : Nat)
    (h : ∀ k, k < start → f k = 0) :
    ((List.range (start + count)).map f).sum =
      ((List.range count).map fun k => f (start + k)).sum := by
  rw [List.range_add, List.map_append, List.sum_append, sum_range_eq_zero f start h]
  simp only [Nat.zero_add, List.map_map, Function.comp_def]

end Brent.Arithmetic.RangeSumSupport
