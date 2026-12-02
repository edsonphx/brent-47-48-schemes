import Brent.Paper2.Residual.GaussianEliminationStages
import Init.Data.Array.MapIdx
import Lean.Elab.Tactic.Omega

/-! Independent row certificates for the original Gaussian elimination loop.

Each row is visited once, and the normalized pivot is fixed before that
loop starts.  The lemmas below preserve the program while allowing its
row equations to be checked separately. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

private def updateRow {α : Type*} [Inhabited α]
    (f : Nat → α → α) (a : Array α) (i : Nat) : Array α :=
  a.set! i (f i a[i]!)

private def applyRows {α : Type*} [Inhabited α]
    (f : Nat → α → α) (a : Array α) (m : Nat) : Array α :=
  (List.range m).foldl (updateRow f) a

private theorem applyRows_succ {α : Type*} [Inhabited α]
    (f : Nat → α → α) (a : Array α) (m : Nat) :
    applyRows f a (m+1) = updateRow f (applyRows f a m) m := by
  simp [applyRows, List.range_succ, List.foldl_append]

private theorem size_applyRows {α : Type*} [Inhabited α]
    (f : Nat → α → α) (a : Array α) (m : Nat) :
    (applyRows f a m).size = a.size := by
  induction m with
  | zero => rfl
  | succ m ih => simp [applyRows_succ, updateRow, ih]

private theorem getElem_applyRows {α : Type*} [Inhabited α]
    (f : Nat → α → α) (a : Array α) (m j : Nat) (hj : j < a.size) :
    (applyRows f a m)[j]'(by simpa [size_applyRows] using hj) =
      if j < m then f j a[j] else a[j] := by
  induction m with
  | zero => simp [applyRows]
  | succ m ih =>
    have hjm : j < (applyRows f a m).size := by simpa [size_applyRows] using hj
    simp only [applyRows_succ, updateRow, Array.set!_eq_setIfInBounds]
    rw [Array.getElem_setIfInBounds hjm]
    by_cases heq : m = j
    · subst j
      have hm : m < (applyRows f a m).size := by simpa [size_applyRows] using hj
      simp [hm, getElem!_pos, ih]
    · simp only [heq, ↓reduceIte, ih]
      by_cases hjlt : j < m
      · simp [hjlt, show j < m+1 by omega]
      · simp [hjlt, show ¬j < m+1 by omega]

private theorem applyRows_eq_mapIdx {α : Type*} [Inhabited α]
    (f : Nat → α → α) (a : Array α) (n : Nat) (hn : a.size = n) :
    applyRows f a n = a.mapIdx f := by
  apply Array.ext
  · simp [size_applyRows]
  · intro j hj hj'
    have hja : j < a.size := by simpa [size_applyRows] using hj
    rw [getElem_applyRows f a n j hja]
    have hjn : j < n := hn ▸ hja
    simp [hjn]

private theorem set_current {α : Type*} [Inhabited α] (a : Array α) (i : Nat) :
    a.setIfInBounds i a[i]! = a := by
  by_cases hi : i < a.size
  · simp [Array.setIfInBounds_def, hi]
  · simp [Array.setIfInBounds_def, hi]

variable {F : Type*} [Field F] [DecidableEq F]
local instance : Inhabited F := ⟨0⟩

/-- The original swap and normalization, before the row loop. -/
def preparedRows (k r : Nat) (a : Rows F) : Rows F :=
  (a.set! r a[k]!).set! k ((a[r]!).map fun x => x / (a[r]!)[k]!)

/-- A single row operation with the original frozen pivot. -/
def eliminatedRow (n k : Nat) (pivot : Array F) (i : Nat) (old : Array F) : Array F :=
  if i != k then
    if old[k]! != 0 then
      ((List.range (2*n)).map (fun j => old[j]! - old[k]!*pivot[j]!)).toArray
    else old
  else old

/-- A row formula for a complete pivot, independent of all other output rows. -/
def rowResult (n k r : Nat) (a : Rows F) (i : Nat) : Array F :=
  let prepared := preparedRows k r a
  eliminatedRow n k prepared[k]! i prepared[i]!

@[simp] theorem size_preparedRows (k r : Nat) (a : Rows F) :
    (preparedRows k r a).size = a.size := by
  simp [preparedRows]

private theorem eliminateAt_eq_fold (n k r : Nat) (a : Rows F) :
    eliminateAt n k r a =
      applyRows (eliminatedRow n k (preparedRows k r a)[k]!) (preparedRows k r a) n := by
  unfold eliminateAt
  simp only [Id.run, Bind.bind, Pure.pure]
  change Id.run (forIn (List.range n) (preparedRows k r a) _) = _
  trans Id.run (forIn (List.range n) (preparedRows k r a)
    (fun i rows => (pure (.yield (updateRow
      (eliminatedRow n k (preparedRows k r a)[k]!) rows i)) : Id (ForInStep (Rows F)))))
  · apply congrArg (fun f : Nat → Rows F → Id (ForInStep (Rows F)) =>
      Id.run (forIn (List.range n) (preparedRows k r a) f))
    funext i rows
    by_cases hi : i != k
    · by_cases hc : (rows[i]!)[k]! != 0
      · simp [hi, hc, updateRow, eliminatedRow, preparedRows, Pure.pure]
      · simp [hi, hc, updateRow, eliminatedRow, set_current, Pure.pure]
    · simp [hi, updateRow, eliminatedRow, set_current, Pure.pure]
  · exact List.forIn_pure_yield_eq_foldl _ _

/-- The exact original inner loop is a simultaneous independent row map. -/
theorem eliminateAt_eq_mapIdx (n k r : Nat) (a : Rows F) (ha : a.size = n) :
    eliminateAt n k r a = (preparedRows k r a).mapIdx
      (eliminatedRow n k (preparedRows k r a)[k]!) := by
  rw [eliminateAt_eq_fold]
  apply applyRows_eq_mapIdx
  simpa using ha

/-- Assemble independently checked rows into the original pivot operation. -/
theorem eliminateAt_eq_of_rows (n k r : Nat) (a b : Rows F)
    (ha : a.size = n) (hb : b.size = n)
    (hrows : ∀ i < n, rowResult n k r a i = b[i]!) :
    eliminateAt n k r a = b := by
  rw [eliminateAt_eq_mapIdx n k r a ha]
  apply Array.ext
  · simp [ha, hb]
  · intro i hi hi'
    have hin : i < n := by simpa [ha] using hi
    have hia : i < (preparedRows k r a).size := by simpa [ha] using hin
    have hia' : i < a.size := by simpa using hia
    simpa [rowResult, getElem!_pos, hia, hia', hi'] using hrows i hin

/-- Small row certificates imply the step equation consumed by staged replay. -/
theorem pivotStep_eq_of_rows (n k r : Nat) (a b : Rows F)
    (hchoice : pivotChoice n k a = some r)
    (ha : a.size = n) (hb : b.size = n)
    (hrows : ∀ i < n, rowResult n k r a i = b[i]!) :
    pivotStep n k a = some b := by
  simp only [pivotStep, hchoice, Option.map_some,
    eliminateAt_eq_of_rows n k r a b ha hb hrows]

end Brent.Paper2.Residual.GaussianEliminationStages
