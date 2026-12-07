import Init

/-! Exact bounded evaluation of an index-independent `ForInStep` loop.
The returned state of `done` is retained, and no input list is constructed. -/

namespace Brent.Paper2.Archive.BoundedIteration

universe u v
variable {α : Type u} {β : Type v}

def run (step : β → ForInStep β) : Nat → β → β
  | 0, s => s
  | n + 1, s =>
      match step s with
      | .done t => t
      | .yield t => run step n t

theorem forIn_eq_run (step : β → ForInStep β) (xs : List α) (s : β) :
    forIn (m := Id) xs s (fun _ t => pure (step t)) = run step xs.length s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.length_cons, run]
    cases hs : step s with
    | done t => rfl
    | yield t => simpa [hs] using ih t

theorem forIn_range_eq_run (step : β → ForInStep β) (fuel : Nat) (s : β) :
    forIn (m := Id) (List.range fuel) s (fun _ t => pure (step t)) =
      run step fuel s :=
  (forIn_eq_run step (List.range fuel) s).trans
    (congrArg (fun n => run step n s) List.length_range)

end Brent.Paper2.Archive.BoundedIteration
