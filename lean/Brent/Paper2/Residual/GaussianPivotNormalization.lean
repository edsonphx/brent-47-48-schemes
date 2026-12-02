import Brent.Paper2.Residual.GaussianEliminationRows
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! Share one checked normalized pivot across all row certificates.

The literal pivot is identified with the original division-based row by
field algebra.  Every remaining numerical row certificate can then use
that literal array without evaluating its divisions again. -/
namespace Brent.Paper2.Residual.GaussianEliminationStages

variable {F : Type*} [Field F] [DecidableEq F]
private local instance : Inhabited F := ⟨0⟩

/-- Certify a normalized row using multiplication only. -/
theorem normalizedPivot_eq_of_product (row pivot : Array F) (denominator : F)
    (hdenominator : denominator ≠ 0) (hsize : row.size = pivot.size)
    (hproduct : ∀ j < pivot.size, pivot[j]! * denominator = row[j]!) :
    row.map (fun x => x / denominator) = pivot := by
  apply Array.ext
  · simpa using hsize
  · intro j hj hp
    have hr : j < row.size := by simpa using hj
    rw [Array.getElem_map]
    apply Eq.symm
    apply (eq_div_iff hdenominator).2
    simpa only [getElem!_pos row j hr, getElem!_pos pivot j hp] using hproduct j hp

/-- The original swap followed by an explicitly certified pivot row. -/
def preparedRowsWithPivot (k r : Nat) (a : Rows F) (pivot : Array F) : Rows F :=
  (a.set! r a[k]!).set! k pivot

/-- The row equation uses the certified pivot without any divisions. -/
def rowResultWithPivot (n k r : Nat) (a : Rows F) (pivot : Array F) (i : Nat) : Array F :=
  let prepared := preparedRowsWithPivot k r a pivot
  eliminatedRow n k prepared[k]! i prepared[i]!

theorem preparedRows_eq_of_normalized_pivot (k r : Nat) (a : Rows F) (pivot : Array F)
    (hpivot : (a[r]!).map (fun x => x / (a[r]!)[k]!) = pivot) :
    preparedRows k r a = preparedRowsWithPivot k r a pivot := by
  simp only [preparedRows, preparedRowsWithPivot, hpivot]

theorem rowResult_eq_of_normalized_pivot (n k r : Nat) (a : Rows F) (pivot : Array F)
    (hpivot : (a[r]!).map (fun x => x / (a[r]!)[k]!) = pivot) (i : Nat) :
    rowResult n k r a i = rowResultWithPivot n k r a pivot i := by
  simp only [rowResult, rowResultWithPivot,
    preparedRows_eq_of_normalized_pivot k r a pivot hpivot]

/-- One normalization certificate and the independent row equations
compute exactly the original pivot step. -/
theorem pivotStep_eq_of_normalized_rows (n k r : Nat) (a b : Rows F) (pivot : Array F)
    (hchoice : pivotChoice n k a = some r)
    (ha : a.size = n) (hb : b.size = n)
    (hpivot : (a[r]!).map (fun x => x / (a[r]!)[k]!) = pivot)
    (hrows : ∀ i < n, rowResultWithPivot n k r a pivot i = b[i]!) :
    pivotStep n k a = some b := by
  apply pivotStep_eq_of_rows n k r a b hchoice ha hb
  intro i hi
  rw [rowResult_eq_of_normalized_pivot n k r a pivot hpivot]
  exact hrows i hi

end Brent.Paper2.Residual.GaussianEliminationStages
