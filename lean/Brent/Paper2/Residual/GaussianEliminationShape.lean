import Brent.Paper2.Residual.GaussianEliminationRowEntries
import Brent.Paper2.Residual.GaussianInputOutputRows
import Init.Data.Array.OfFn

/-! Shape invariants for the exact augmented arrays used by Gaussian replay. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

/-- The original augmented state has `n` rows, each with `2*n` entries. -/
def AugmentedShape (n : Nat) (a : Rows F) : Prop :=
  a.size = n ∧ ∀ row ∈ a, row.size = 2 * n

theorem AugmentedShape.row_size {n : Nat} {a : Rows F}
    (ha : AugmentedShape n a) (i : Nat) (hi : i < n) :
    (a[i]!).size = 2 * n := by
  have hia : i < a.size := by simpa [ha.1] using hi
  rw [getElem!_pos a i hia]
  exact ha.2 _ (Array.getElem_mem hia)

theorem AugmentedShape.set_row {n : Nat} {a : Rows F}
    (ha : AugmentedShape n a) (i : Nat) (row : Array F)
    (hrow : row.size = 2 * n) :
    AugmentedShape n (a.set! i row) := by
  refine ⟨by simpa using ha.1, ?_⟩
  intro other hother
  change other ∈ a.setIfInBounds i row at hother
  rcases Array.mem_or_eq_of_mem_setIfInBounds hother with hold | rfl
  · exact ha.2 _ hold
  · exact hrow

theorem initialRows_shape {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    AugmentedShape n (initialRows M) := by
  refine ⟨initialRows_size M, ?_⟩
  intro row hrow
  simp only [initialRows, List.toArray_ofFn] at hrow
  obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hrow
  simp

theorem AugmentedShape.preparedRows {n : Nat} {a : Rows F}
    (ha : AugmentedShape n a) (k r : Nat) (hk : k < n) (hr : r < n) :
    AugmentedShape n (preparedRows k r a) := by
  have hswap := ha.set_row r a[k]! (ha.row_size k hk)
  have hnormalized : ((a[r]!).map (fun x => x / (a[r]!)[k]!)).size = 2 * n := by
    simpa using ha.row_size r hr
  simpa only [preparedRows] using
    hswap.set_row k ((a[r]!).map (fun x => x / (a[r]!)[k]!)) hnormalized

theorem AugmentedShape.eliminateAt {n : Nat} {a : Rows F}
    (ha : AugmentedShape n a) (k r : Nat) (hk : k < n) (hr : r < n) :
    AugmentedShape n (eliminateAt n k r a) := by
  have hp := ha.preparedRows k r hk hr
  refine ⟨size_eliminateAt n k r a ha.1, ?_⟩
  intro row hrow
  rw [eliminateAt_eq_mapIdx n k r a ha.1] at hrow
  obtain ⟨i, hi, rfl⟩ := Array.mem_mapIdx.mp hrow
  exact size_eliminatedRow n k i _ _ (hp.2 _ (Array.getElem_mem hi))

end Brent.Paper2.Residual.GaussianEliminationStages
