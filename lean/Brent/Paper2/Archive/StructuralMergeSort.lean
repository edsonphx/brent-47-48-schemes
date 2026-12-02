import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! A structurally recursive implementation of the existing stable merge sort.
The explicit recursion bounds make closed sparse-polynomial certificates
reducible by the kernel. The equality theorem holds for every Boolean
comparison, so this changes neither term order nor coefficient data. -/
namespace Brent.Paper2.Archive.StructuralMergeSort

variable {α : Type*}

def mergeWithFuel (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | fuel+1, x::xs, y::ys =>
    if le x y then x :: mergeWithFuel le fuel xs (y::ys)
    else y :: mergeWithFuel le fuel (x::xs) ys

theorem mergeWithFuel_eq (le : α → α → Bool) (fuel : Nat)
    (xs ys : List α) (h : xs.length + ys.length ≤ fuel) :
    mergeWithFuel le fuel xs ys = List.merge xs ys le := by
  induction fuel generalizing xs ys with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    subst ys
    simp [mergeWithFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [mergeWithFuel]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeWithFuel]
      | cons y ys =>
        rw [mergeWithFuel,List.merge]
        split
        · congr 1
          apply ih
          simp only [List.length_cons] at h ⊢
          omega
        · congr 1
          apply ih
          simp only [List.length_cons] at h ⊢
          omega

def merge (le : α → α → Bool) (xs ys : List α) : List α :=
  mergeWithFuel le (xs.length + ys.length) xs ys

theorem merge_eq (le : α → α → Bool) (xs ys : List α) :
    merge le xs ys = List.merge xs ys le :=
  mergeWithFuel_eq le _ xs ys le_rfl

def sortWithFuel (le : α → α → Bool) : Nat → List α → List α
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | fuel+1, x::y::xs =>
    let zs := x::y::xs
    let mid := (zs.length+1)/2
    merge le (sortWithFuel le fuel (zs.take mid))
      (sortWithFuel le fuel (zs.drop mid))

theorem sortWithFuel_eq (le : α → α → Bool) (fuel : Nat)
    (xs : List α) (h : xs.length ≤ fuel) :
    sortWithFuel le fuel xs = List.mergeSort xs le := by
  induction fuel generalizing xs with
  | zero =>
    have hx : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    simp [sortWithFuel]
  | succ fuel ih =>
    cases xs with
    | nil => simp [sortWithFuel]
    | cons x xs =>
      cases xs with
      | nil => simp [sortWithFuel]
      | cons y xs =>
        have hl : ((x::y::xs).take (((x::y::xs).length+1)/2)).length ≤ fuel := by
          simp only [List.length_take,List.length_cons] at h ⊢
          omega
        have hr : ((x::y::xs).drop (((x::y::xs).length+1)/2)).length ≤ fuel := by
          simp only [List.length_drop,List.length_cons] at h ⊢
          omega
        rw [sortWithFuel,merge_eq,ih _ hl,ih _ hr]
        conv_rhs => rw [List.mergeSort]
        simp only [List.MergeSort.Internal.splitInTwo_fst,
          List.MergeSort.Internal.splitInTwo_snd]

def sort (xs : List α) (le : α → α → Bool) : List α :=
  sortWithFuel le xs.length xs

theorem sort_eq_mergeSort (xs : List α) (le : α → α → Bool) :
    sort xs le = List.mergeSort xs le :=
  sortWithFuel_eq le _ xs le_rfl

theorem perm (xs : List α) (le : α → α → Bool) :
    (sort xs le).Perm xs := by
  rw [sort_eq_mergeSort]
  exact List.mergeSort_perm xs le

end Brent.Paper2.Archive.StructuralMergeSort
