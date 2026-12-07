import Brent.Paper2.Archive.Transport.TextCore

/-! Exact composition of the unchanged delimiter parser across byte blocks.
Empty fields and fields crossing block boundaries are retained. -/

namespace Brent.Paper2.Archive.ActualTransport.ParserConcatenation

def joinParts : List (List Nat) → List (List Nat) → List (List Nat)
  | [], ys => ys
  | [x], [] => [x]
  | [x], y :: ys => (x ++ y) :: ys
  | x :: y :: xs, ys => x :: joinParts (y :: xs) ys

private def step (delimiter c : Nat) (acc : List (List Nat)) : List (List Nat) :=
  if c = delimiter then [] :: acc
  else match acc with
    | [] => [[c]]
    | a :: rest => (c :: a) :: rest

private theorem split_nil (delimiter : Nat) : split delimiter [] = [[]] := rfl

private theorem split_cons (delimiter c : Nat) (xs : List Nat) :
    split delimiter (c :: xs) = step delimiter c (split delimiter xs) := by
  rw [split_eq_foldr delimiter (c :: xs), split_eq_foldr delimiter xs]
  rfl

private theorem step_ne_nil (delimiter c : Nat) (acc : List (List Nat)) :
    step delimiter c acc ≠ [] := by
  by_cases h : c = delimiter <;> cases acc <;> simp [step, h]

private theorem split_ne_nil (delimiter : Nat) (xs : List Nat) :
    split delimiter xs ≠ [] := by
  cases xs with
  | nil => simp [split_nil]
  | cons c xs =>
      rw [split_cons]
      exact step_ne_nil delimiter c (split delimiter xs)

private theorem joinParts_step (delimiter c : Nat) (parts continuation : List (List Nat))
    (h : parts ≠ []) :
    joinParts (step delimiter c parts) continuation =
      step delimiter c (joinParts parts continuation) := by
  cases parts with
  | nil => exact False.elim (h rfl)
  | cons p ps =>
    cases ps with
    | nil =>
      cases continuation <;> by_cases hc : c = delimiter <;> simp [step, joinParts, hc]
    | cons q qs =>
      by_cases hc : c = delimiter <;> simp [step, joinParts, hc]

theorem split_append (delimiter : Nat) (xs ys : List Nat) :
    split delimiter (xs ++ ys) = joinParts (split delimiter xs) (split delimiter ys) := by
  induction xs with
  | nil =>
    simp only [List.nil_append, split_nil]
    cases h : split delimiter ys with
    | nil => exact False.elim (split_ne_nil delimiter ys h)
    | cons p ps => simp [joinParts]
  | cons c xs ih =>
    rw [List.cons_append, split_cons, ih, split_cons]
    exact (joinParts_step delimiter c (split delimiter xs) (split delimiter ys)
      (split_ne_nil delimiter xs)).symm

theorem joinParts_cons_length (x : List Nat) (xs : List (List Nat))
    (y : List Nat) (ys : List (List Nat)) :
    (joinParts (x :: xs) (y :: ys)).length + 1 =
      (x :: xs).length + (y :: ys).length := by
  induction xs generalizing x with
  | nil =>
    simp only [joinParts, List.length_cons, List.length_nil]
    omega
  | cons z zs ih =>
    have h := ih z
    simp only [joinParts, List.length_cons] at h ⊢
    omega

theorem split_append_length (delimiter : Nat) (xs ys : List Nat) :
    (split delimiter (xs ++ ys)).length + 1 =
      (split delimiter xs).length + (split delimiter ys).length := by
  cases hx : split delimiter xs with
  | nil => exact False.elim (split_ne_nil delimiter xs hx)
  | cons x xt =>
    cases hy : split delimiter ys with
    | nil => exact False.elim (split_ne_nil delimiter ys hy)
    | cons y yt =>
      simpa only [split_append, hx, hy] using joinParts_cons_length x xt y yt

end Brent.Paper2.Archive.ActualTransport.ParserConcatenation
