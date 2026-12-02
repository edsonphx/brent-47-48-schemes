import Brent.Paper2.Residual.GaussianInverseProgram
import Init.Data.List.Monadic

/-! Exact staged replay of the existing Gaussian inverse generator.

The input matrix, pivot search, row operations and final extraction are
unchanged. A successful certificate supplies the intermediate arrays and
checks each original pivot step. The composition theorem then identifies
the result with `InverseReplay.inverseArray`, including its early-return
semantics, without a monolithic reduction of the complete computation. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
local instance : Inhabited F := ⟨0⟩

abbrev Rows (F : Type*) := Array (Array F)

def initialRows {n : Nat} (M : Matrix (Fin n) (Fin n) F) : Rows F :=
  (List.ofFn fun i : Fin n =>
    (List.ofFn fun j : Fin (2*n) =>
      if h : j.val < n then M i ⟨j.val, h⟩
      else if i.val = j.val-n then 1 else 0).toArray).toArray

def pivotChoice (n k : Nat) (a : Rows F) : Option Nat :=
  (List.range n).find? (fun i => decide (k ≤ i) && ((a[i]!)[k]! != 0))

def eliminateAt (n k r : Nat) (a : Rows F) : Rows F := Id.run do
  let row := a[r]!
  let mut a := a.set! r a[k]!
  a := a.set! k (row.map fun x => x / row[k]!)
  let pivot := a[k]!
  for i in List.range n do
    if i != k then
      let old := a[i]!
      let c := old[k]!
      if c != 0 then
        a := a.set! i ((List.range (2*n)).map
          (fun j => old[j]! - c*pivot[j]!)).toArray
  return a

def pivotStep (n k : Nat) (a : Rows F) : Option (Rows F) :=
  (pivotChoice n k a).map (fun r => eliminateAt n k r a)

def extractRows (n : Nat) (a : Rows F) : Rows F :=
  a.map (fun r => r.extract n (2*n))

def replay (n : Nat) : List Nat → Rows F → Option (Rows F)
  | [], a => some a
  | k :: ks, a => (pivotStep n k a).bind (replay n ks)

@[simp] theorem replay_nil (n : Nat) (a : Rows F) :
    replay n [] a = some a := rfl

theorem replay_cons (n k : Nat) (ks : List Nat) (a : Rows F) :
    replay n (k :: ks) a = (pivotStep n k a).bind (replay n ks) := rfl

private abbrev LoopState (F : Type*) := MProd (Option (Rows F)) (Rows F)

private def loopStep (n k : Nat) (s : LoopState F) : Id (ForInStep (LoopState F)) :=
  match pivotChoice n k s.snd with
  | none => .done ⟨some #[], s.snd⟩
  | some r => .yield ⟨none, eliminateAt n k r s.snd⟩

private def finish (n : Nat) (s : LoopState F) : Rows F :=
  match s.fst with
  | none => extractRows n s.snd
  | some a => a

private theorem original_loop {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    InverseReplay.inverseArray M =
      finish n (Id.run (forIn (List.range n) ⟨none, initialRows M⟩ (loopStep n))) := by
  unfold InverseReplay.inverseArray
  simp only [Id.run, Bind.bind, Pure.pure]
  apply congrArg (finish n)
  apply congrArg (fun f : Nat → LoopState F → Id (ForInStep (LoopState F)) =>
    Id.run (forIn (List.range n) ⟨none, initialRows M⟩ f))
  funext k s
  unfold loopStep
  cases e : pivotChoice n k s.snd <;>
    simp only [pivotChoice] at e <;>
    simp [e, eliminateAt, Id.run, Bind.bind, Pure.pure]

private theorem loopStep_of_success (n k : Nat) (a b : Rows F)
    (h : pivotStep n k a = some b) :
    loopStep n k ⟨none, a⟩ = .yield ⟨none, b⟩ := by
  unfold pivotStep at h
  cases e : pivotChoice n k a with
  | none => simp [e] at h
  | some r =>
    simp only [e, Option.map_some, Option.some.injEq] at h
    simp only [loopStep, e, h]

private theorem loop_of_replay (n : Nat) (ks : List Nat) (a b : Rows F)
    (h : replay n ks a = some b) :
    Id.run (forIn ks ⟨none, a⟩ (loopStep n)) = (⟨none, b⟩ : LoopState F) := by
  induction ks generalizing a with
  | nil =>
    simp only [replay_nil, Option.some.injEq] at h
    subst a
    rfl
  | cons k ks ih =>
    cases e : pivotStep n k a with
    | none => simp only [replay_cons, e, Option.bind_none] at h; contradiction
    | some c =>
      have hrest : replay n ks c = some b := by
        simpa only [replay_cons, e, Option.bind_some] using h
      rw [List.forIn_cons]
      rw [loopStep_of_success n k a c e]
      exact ih c hrest

/-- A checked sequence of the original pivot operations computes the
original inverse array; no statement about a replacement inverse is used. -/
theorem inverseArray_eq_of_replay {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (a : Rows F)
    (h : replay n (List.range n) (initialRows M) = some a) :
    InverseReplay.inverseArray M = extractRows n a := by
  rw [original_loop, loop_of_replay n _ _ _ h]
  rfl

theorem replay_append (n : Nat) (xs ys : List Nat) (a : Rows F) :
    replay n (xs ++ ys) a = (replay n xs a).bind (replay n ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.cons_append, replay_cons]
    cases e : pivotStep n k a with
    | none => rfl
    | some c => exact ih c

/-- Each array is checked once. The numerical certificate may split the
finite family of transition equations into separate kernel declarations. -/
theorem replay_range (n : Nat) (states : Nat → Rows F)
    (hstep : ∀ k < n, pivotStep n k (states k) = some (states (k+1))) :
    replay n (List.range n) (states 0) = some (states n) := by
  have h : ∀ m ≤ n, replay n (List.range m) (states 0) = some (states m) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, replay_append, ih (Nat.le_of_succ_le hm)]
      simpa only [Option.bind_some, replay_cons, hstep m (Nat.lt_of_succ_le hm),
        replay_nil]
  exact h n (Nat.le_refl n)

/-- The final composition gate for a staged numerical certificate. -/
theorem inverseArray_eq_of_stages {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (states : Nat → Rows F)
    (hinit : initialRows M = states 0)
    (hstep : ∀ k < n, pivotStep n k (states k) = some (states (k+1))) :
    InverseReplay.inverseArray M = extractRows n (states n) := by
  apply inverseArray_eq_of_replay
  rw [hinit]
  exact replay_range n states hstep

end Brent.Paper2.Residual.GaussianEliminationStages
