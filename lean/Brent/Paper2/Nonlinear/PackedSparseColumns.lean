import Brent.Paper2.Nonlinear.PackedModularWitness
/-! Exact sparse-column transport for packed natural matrix products.

The checker scans every original column entry in order. It consumes an untrusted
index/coefficient pair only at its matching row, checks zero at each omitted row,
and requires the supplied list to be exhausted. Its soundness theorem transports
the short list dot product to the original full natural product. No matrix data,
rank statement, or kernel trust boundary is changed.
-/
namespace Brent.Paper2.Nonlinear.PackedModular.SparseColumns
open scoped BigOperators

def check (entry : Nat → Nat) : Nat → Nat → List (Nat × Nat) → Bool
  | 0, _, xs => xs.isEmpty
  | n + 1, k, [] => (entry k == 0) && check entry n (k + 1) []
  | n + 1, k, a :: xs =>
    if a.1 = k then (entry k == a.2) && check entry n (k + 1) xs
    else (entry k == 0) && check entry n (k + 1) (a :: xs)

private def denseDot (entry weight : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, k => weight k * entry k + denseDot entry weight n (k + 1)

private theorem denseDot_eq_sum (entry weight : Nat → Nat) (n k : Nat) :
    denseDot entry weight n k =
      ∑ t : Fin n, weight (k + t.val) * entry (k + t.val) := by
  induction n generalizing k with
  | zero => simp [denseDot]
  | succ n ih =>
    rw [denseDot, Fin.sum_univ_succ, ih]
    simp only [Fin.val_zero, Fin.val_succ, Nat.add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    simp [Nat.add_comm, Nat.add_left_comm]

private theorem check_sound (entry weight : Nat → Nat) (n k : Nat)
    (xs : List (Nat × Nat)) (h : check entry n k xs = true) :
    denseDot entry weight n k = (xs.map (fun a => weight a.1 * a.2)).sum := by
  induction n generalizing k xs with
  | zero =>
    cases xs with
    | nil => simp [denseDot]
    | cons a xs => simp [check] at h
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [check, Bool.and_eq_true, beq_iff_eq] at h
      rw [denseDot, h.1, Nat.mul_zero, Nat.zero_add]
      exact ih (k + 1) [] h.2
    | cons a xs =>
      by_cases ha : a.1 = k
      · simp only [check, if_pos ha, Bool.and_eq_true, beq_iff_eq] at h
        rw [denseDot, h.1, ih (k + 1) xs h.2]
        simp only [List.map_cons, List.sum_cons, ha]
      · simp only [check, if_neg ha, Bool.and_eq_true, beq_iff_eq] at h
        rw [denseDot, h.1, Nat.mul_zero, Nat.zero_add]
        exact ih (k + 1) (a :: xs) h.2

theorem naturalProduct_eq_sparse {n : Nat} (left right : Array Nat)
    (i j : Fin n) (xs : List (Nat × Nat))
    (h : check (fun k => naturalEntry right k j.val) n 0 xs = true) :
    naturalProduct left right i j =
      (xs.map (fun a => naturalEntry left i.val a.1 * a.2)).sum := by
  have hs := check_sound (fun k => naturalEntry right k j.val)
    (fun k => naturalEntry left i.val k) n 0 xs h
  simpa only [denseDot_eq_sum, Nat.zero_add, naturalProduct] using hs
end Brent.Paper2.Nonlinear.PackedModular.SparseColumns
