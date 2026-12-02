import Brent.Paper2.Residual.GaussianEliminationShape
import Init.Data.Array.Extract
import Mathlib.Data.Matrix.Diagonal

/-! Mathematical blocks of the unchanged augmented state, including the exact
final extraction and the existing raw inverse getter. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

def leftBlock (n : Nat) (a : Rows F) : Matrix (Fin n) (Fin n) F :=
  fun i j => (a[i.val]!)[j.val]!

def rightBlock (n : Nat) (a : Rows F) : Matrix (Fin n) (Fin n) F :=
  fun i j => (a[i.val]!)[n + j.val]!

theorem leftBlock_initialRows {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    leftBlock n (initialRows M) = M := by
  funext i j
  have hj : j.val < 2 * n := by omega
  change ((initialRows M)[i.val]!)[j.val]! = M i j
  rw [initialRows_get]
  simp [initialRow, List.toArray_ofFn, j.isLt, hj]

theorem rightBlock_initialRows {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    rightBlock n (initialRows M) = (1 : Matrix (Fin n) (Fin n) F) := by
  funext i j
  have hj : n + j.val < 2 * n := by omega
  have hnot : ¬n + j.val < n := by omega
  change ((initialRows M)[i.val]!)[n + j.val]! =
    (1 : Matrix (Fin n) (Fin n) F) i j
  rw [initialRows_get]
  simp [initialRow, List.toArray_ofFn, hj, hnot, Matrix.one_apply, Fin.ext_iff]

theorem extractRows_get_eq_rightBlock (n : Nat) (a : Rows F)
    (ha : AugmentedShape n a) :
    (fun i j : Fin n => ((extractRows n a).getD i.val #[]).getD j.val 0) =
      rightBlock n a := by
  funext i j
  have hia : i.val < a.size := by simpa [ha.1] using i.isLt
  have hiout : i.val < (extractRows n a).size := by
    simpa only [extractRows, Array.size_map] using hia
  rw [← Array.getElem_eq_getD (xs := extractRows n a) (i := i.val)
    (h := hiout) (#[] : Array F)]
  have hrow : (extractRows n a)[i.val]'hiout = (a[i.val]!).extract n (2 * n) := by
    simp only [extractRows, Array.getElem_map, getElem!_pos a i.val hia]
  rw [hrow]
  have hsize := ha.row_size i.val i.isLt
  have hj : j.val < ((a[i.val]!).extract n (2 * n)).size := by
    simpa [hsize, two_mul] using j.isLt
  have hj' : n + j.val < (a[i.val]!).size := by
    rw [hsize]
    omega
  rw [← Array.getElem_eq_getD (xs := (a[i.val]!).extract n (2 * n))
    (i := j.val) (h := hj) (0 : F)]
  change ((a[i.val]!).extract n (2 * n))[j.val]'hj = (a[i.val]!)[n + j.val]!
  rw [Array.getElem_extract, getElem!_pos _ (n + j.val) hj']

/-- Successful replay and valid shape identify the original raw getter with
the right block. The algebraic invariant is proved separately. -/
theorem inverse_eq_rightBlock_of_replay {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (a : Rows F)
    (ha : AugmentedShape n a)
    (h : replay n (List.range n) (initialRows M) = some a) :
    InverseReplay.inverse M = rightBlock n a := by
  unfold InverseReplay.inverse
  rw [inverseArray_eq_of_replay M a h]
  exact extractRows_get_eq_rightBlock n a ha

end Brent.Paper2.Residual.GaussianEliminationStages
