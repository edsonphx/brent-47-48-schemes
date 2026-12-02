import Brent.Paper2.Residual.GaussianEliminationRows
import Init.Data.List.Nat.Range

/-! Entry formulas for the unchanged Gaussian row operations. The original
zero-coefficient skip is retained by definition and simplified mathematically
in the formula. No pivot-success or inverse-correctness fact is assumed. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
local instance : Inhabited F := ⟨0⟩

theorem size_eliminatedRow (n k i : Nat) (pivot old : Array F)
    (hold : old.size = 2 * n) :
    (eliminatedRow n k pivot i old).size = 2 * n := by
  by_cases hi : i = k <;> by_cases hc : old[k]! = 0 <;>
    simp [eliminatedRow, hi, hc, hold]

/-- A skipped zero-coefficient operation has exactly the same scalar formula.
No size assumption on either input row is needed for this getter identity. -/
theorem eliminatedRow_get (n k i j : Nat) (pivot old : Array F)
    (hj : j < 2 * n) :
    (eliminatedRow n k pivot i old)[j]! =
      if i = k then old[j]!
      else old[j]! - old[k]! * pivot[j]! := by
  by_cases hi : i = k
  · simp [eliminatedRow, hi]
  · by_cases hc : old[k]! = 0
    · simp [eliminatedRow, hi, hc]
    · simp [eliminatedRow, hi, hc, hj]

theorem size_eliminateAt (n k r : Nat) (a : Rows F) (ha : a.size = n) :
    (eliminateAt n k r a).size = n := by
  rw [eliminateAt_eq_mapIdx n k r a ha]
  simp [ha]

/-- The existing exact imperative-loop bridge yields each original output row. -/
theorem eliminateAt_get_row (n k r i : Nat) (a : Rows F)
    (ha : a.size = n) (hi : i < n) :
    (eliminateAt n k r a)[i]! = rowResult n k r a i := by
  rw [eliminateAt_eq_mapIdx n k r a ha]
  have hip : i < (preparedRows k r a).size := by simpa [ha] using hi
  have himap : i < ((preparedRows k r a).mapIdx
      (eliminatedRow n k (preparedRows k r a)[k]!)).size := by
    simpa only [Array.size_mapIdx] using hip
  dsimp only [rowResult]
  rw [getElem!_pos _ i himap, Array.getElem_mapIdx, getElem!_pos _ i hip]

/-- A pointwise refinement of the exact original pivot operation. -/
theorem eliminateAt_get_entry (n k r i j : Nat) (a : Rows F)
    (ha : a.size = n) (hi : i < n) (hj : j < 2 * n) :
    ((eliminateAt n k r a)[i]!)[j]! =
      if i = k then ((preparedRows k r a)[i]!)[j]!
      else ((preparedRows k r a)[i]!)[j]! -
        ((preparedRows k r a)[i]!)[k]! * ((preparedRows k r a)[k]!)[j]! := by
  rw [eliminateAt_get_row n k r i a ha hi]
  exact eliminatedRow_get n k i j (preparedRows k r a)[k]!
    (preparedRows k r a)[i]! hj

end Brent.Paper2.Residual.GaussianEliminationStages
