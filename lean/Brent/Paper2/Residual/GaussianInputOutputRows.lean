import Brent.Paper2.Residual.GaussianEliminationStages
import Init.Data.Array.Lemmas
import Init.Data.List.OfFn

/-! Assemble row certificates for the unchanged Gaussian input and output.

The literal row formula avoids evaluating every row while checking one
input certificate.  The final extraction is likewise assembled from its
individual rows, preserving both operations of the original program. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

/-- One row of the original matrix augmented by the identity matrix. -/
def initialRow {n : Nat} (M : Matrix (Fin n) (Fin n) F) (i : Fin n) : Array F :=
  (List.ofFn fun j : Fin (2*n) =>
    if h : j.val < n then M i ⟨j.val, h⟩
    else if i.val = j.val-n then 1 else 0).toArray

@[simp] theorem initialRows_size {n : Nat} (M : Matrix (Fin n) (Fin n) F) :
    (initialRows M).size = n := by
  simp [initialRows]

theorem initialRows_get {n : Nat} (M : Matrix (Fin n) (Fin n) F) (i : Fin n) :
    (initialRows M)[i.val]! = initialRow M i := by
  have hi : i.val < (initialRows M).size := by simpa using i.isLt
  rw [getElem!_pos (initialRows M) i.val hi]
  simp only [initialRows, initialRow, List.getElem_toArray, List.getElem_ofFn]

/-- Independent input-row equalities certify the original augmentation. -/
theorem initialRows_eq_of_rows {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) (b : Rows F)
    (hb : b.size = n)
    (hrows : ∀ i : Fin n, initialRow M i = b[i.val]!) :
    initialRows M = b := by
  apply Array.ext
  · simp only [initialRows_size, hb]
  · intro i hi hi'
    have hin : i < n := by simpa only [initialRows_size] using hi
    have hrow := hrows ⟨i, hin⟩
    rw [← initialRows_get M ⟨i, hin⟩] at hrow
    change (initialRows M)[i]! = b[i]! at hrow
    rw [getElem!_pos (initialRows M) i hi, getElem!_pos b i hi'] at hrow
    exact hrow

/-- Independent extracted rows certify the original final array map. -/
theorem extractRows_eq_of_rows (n : Nat) (a b : Rows F)
    (hsize : a.size = b.size)
    (hrows : ∀ i < a.size, (a[i]!).extract n (2*n) = b[i]!) :
    extractRows n a = b := by
  apply Array.ext
  · simp only [extractRows, Array.size_map, hsize]
  · intro i hi hi'
    have hia : i < a.size := by simpa only [extractRows, Array.size_map] using hi
    simpa only [extractRows, Array.getElem_map,
      getElem!_pos a i hia, getElem!_pos b i hi'] using hrows i hia

end Brent.Paper2.Residual.GaussianEliminationStages
