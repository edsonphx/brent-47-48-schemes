import Brent.Paper2.Orbit.Base
import Mathlib.Data.List.OfFn

/-! The original row, the packed trace and the public checker remain intact.
Split source reconstruction from the elimination replay. -/
namespace Brent.Paper2.Orbit
open Brent.PackedRank

private theorem pack_two_second (xs : SparseRow.Row) : (pack 2 xs).two = 0 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rcases a with ⟨j,v⟩
    rfl

private theorem pack_two_append (xs ys : SparseRow.Row) :
    pack 2 (xs ++ ys) = add 2 (pack 2 xs) (pack 2 ys) := by
  induction xs with
  | nil =>
    cases h : pack 2 ys with
    | mk a b =>
      have hb : b = 0 := by simpa only [h] using pack_two_second ys
      simp [pack,add,zero,h,hb]
  | cons a xs ih =>
    rcases a with ⟨j,v⟩
    simp only [List.cons_append,pack,ih]
    simp [add,Nat.xor_assoc]

private theorem pack_filter_flatten (xs : List SparseRow.Row) :
    pack 2 (xs.flatten.filter (fun x => x.2 != 0)) =
      (xs.map (fun x => pack 2 (x.filter (fun a => a.2 != 0)))).foldr (add 2) zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatten_cons,List.filter_append,pack_two_append,List.map_cons,
      List.foldr_cons,ih]

/-- An exact 376-coordinate part of the original 2256-coordinate row. -/
def sourceChunk (p : BinaryPoint) (g : Generator 47) (b : Fin 6) : Row :=
  pack 2 (SparseRow.ofIndexed (fun j : Fin 376 =>
    let i : Fin 2256 := ⟨b.val * 376 + j.val, by omega⟩
    (i.val, coefficient (binaryInt p) g ((variableNumber 47).symm i))))

theorem pack_original_chunks (p : BinaryPoint) (g : Generator 47) :
    pack 2 (original p g) = (List.ofFn (sourceChunk p g)).foldr (add 2) zero := by
  unfold original sourceChunk SparseRow.ofIndexed
  rw [List.ofFn_mul (m := 6) (n := 376), pack_filter_flatten, List.map_ofFn]

/-- Eight-index closed kernel decisions cover all actual indices. -/
theorem all_of_blocks8 {n : Nat} [NeZero n] (f : Fin n → Bool) (m : Nat)
    (hm : n ≤ 8*m)
    (h : ∀ b : Fin m, ∀ j : Fin 8,
      f (Fin.ofNat n (8*b.val+j.val)) = true) :
    ∀ i, f i = true := by
  intro i
  have hil := i.isLt
  let b : Fin m := ⟨i.val / 8, by omega⟩
  let j : Fin 8 := ⟨i.val % 8, Nat.mod_lt _ (by decide)⟩
  have hi : Fin.ofNat n (8*b.val+j.val) = i := by
    apply Fin.ext
    change (8*(i.val/8)+i.val%8)%n = i.val
    rw [Nat.div_add_mod, Nat.mod_eq_of_lt i.isLt]
  rw [← hi]
  exact h b j

end Brent.Paper2.Orbit
