import Brent.Paper2.Residual.GaussianEliminationShape

/-! Pointwise formulas for the original swap and pivot normalization. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

theorem preparedRows_get_row (n k r i : Nat) (a : Rows F)
    (ha : a.size = n) (hi : i < n) :
    (preparedRows k r a)[i]! =
      if i = k then (a[r]!).map (fun x => x / (a[r]!)[k]!)
      else if i = r then a[k]! else a[i]! := by
  have hia : i < a.size := by simpa [ha] using hi
  simp [preparedRows, Array.getElem_setIfInBounds, hia, eq_comm]

theorem preparedRows_get_entry (n k r i j : Nat) (a : Rows F)
    (ha : AugmentedShape n a) (hi : i < n) (hr : r < n) (hj : j < 2 * n) :
    ((preparedRows k r a)[i]!)[j]! =
      if i = k then (a[r]!)[j]! / (a[r]!)[k]!
      else if i = r then (a[k]!)[j]! else (a[i]!)[j]! := by
  rw [preparedRows_get_row n k r i a ha.1 hi]
  by_cases hik : i = k
  · have hjr : j < (a[r]!).size := by simpa [ha.row_size r hr] using hj
    simp [hik, hjr]
  · by_cases hir : i = r
    · subst i
      simp [hik]
    · simp [hik, hir]

end Brent.Paper2.Residual.GaussianEliminationStages
