import Brent.Paper2.Archive.BoundedIteration

/-! Exact composition of bounded loops whose stopping states remain fixed. -/
namespace Brent.Paper2.Archive.BoundedIteration

universe u
variable {β : Type u}

theorem run_fixed (step : β → ForInStep β) (s : β)
    (hs : step s = .done s) (fuel : Nat) : run step fuel s = s := by
  cases fuel <;> simp only [run, hs]

theorem run_add (step : β → ForInStep β)
    (hstop : ∀ s t, step s = .done t → step t = .done t)
    (first rest : Nat) (s : β) :
    run step (first + rest) s = run step rest (run step first s) := by
  induction first generalizing s with
  | zero => simp only [Nat.zero_add, run]
  | succ first ih =>
    rw [Nat.succ_add]
    cases hs : step s with
    | done t =>
      simp only [run, hs]
      exact (run_fixed step t (hstop s t hs) rest).symm
    | yield t =>
      simpa only [run, hs] using ih t

end Brent.Paper2.Archive.BoundedIteration
