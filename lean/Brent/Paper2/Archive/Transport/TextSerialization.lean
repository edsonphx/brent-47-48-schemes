import Brent.Paper2.Archive.Transport.ParserConcatenation

/-! Inversion of the unchanged text splitter on certified delimiter-free
fields. Empty fields and trailing empty fields are included. -/
namespace Brent.Paper2.Archive.ActualTransport.TextSerialization

structure Field (delimiter : Nat) where
  bytes : List Nat
  absent : delimiter ∉ bytes

def joinFields {delimiter : Nat} : List (Field delimiter) → List Nat
  | [] => []
  | [x] => x.bytes
  | x :: y :: rest => x.bytes ++ delimiter :: joinFields (y :: rest)

theorem split_no_mem (delimiter : Nat) (xs : List Nat) (h : delimiter ∉ xs) :
    split delimiter xs = [xs] := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    have hc : c ≠ delimiter := by
      intro he
      exact h (List.mem_cons.mpr (Or.inl he.symm))
    have ht : delimiter ∉ xs := fun hm => h (List.mem_cons.mpr (Or.inr hm))
    rw [split_eq_foldr, List.foldr_cons, ← split_eq_foldr delimiter xs, ih ht]
    simp [hc]

theorem split_delimiter_cons (delimiter : Nat) (xs : List Nat) :
    split delimiter (delimiter :: xs) = [] :: split delimiter xs := by
  rw [split_eq_foldr delimiter (delimiter :: xs), split_eq_foldr delimiter xs]
  simp

theorem split_join_cons {delimiter : Nat} (x : Field delimiter) (xs : List (Field delimiter)) :
    split delimiter (joinFields (x :: xs)) = x.bytes :: xs.map Field.bytes := by
  induction xs generalizing x with
  | nil => simpa only [joinFields, List.map_nil] using split_no_mem delimiter x.bytes x.absent
  | cons y ys ih =>
    rw [joinFields, ParserConcatenation.split_append,
      split_no_mem delimiter x.bytes x.absent, split_delimiter_cons, ih y]
    simp [ParserConcatenation.joinParts]

theorem split_join {delimiter : Nat} (xs : List (Field delimiter)) (h : xs ≠ []) :
    split delimiter (joinFields xs) = xs.map Field.bytes := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons x xs => exact split_join_cons x xs

end Brent.Paper2.Archive.ActualTransport.TextSerialization
