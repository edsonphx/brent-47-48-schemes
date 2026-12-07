import Brent.Paper2.Residual.ActualAnchorPhysicalMinorPackedRows
import Brent.Paper2.Residual.ActualAnchorPhysicalMinorSparseColumns
/-! Natural arithmetic for independently checkable physical-minor product rows.
This module uses a shared core-only provider for the exact original packed rows.
The original public definitions and mathematical bindings are preserved. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

def naturalEntry (rows : Array Nat) (i j : Nat) : Nat :=
  (rows.getD i 0 >>> (12 * j)) % 4096

def minorRows : Array Nat := PackedRows.minorRows

def inverseRows : Array Nat := PackedRows.inverseRows

/-- The original full natural sum, retained as the specification. -/
def denseValue (i j : Fin 172) : Nat :=
  ((List.range 172).map fun k =>
    naturalEntry inverseRows i.val k * naturalEntry minorRows k j.val).sum

/-- Evaluate only the checked nonzero entries of the original column.
Bind the inverse row once, outside the inner product. -/
def sparseValue (i j : Fin 172) : Nat :=
  let row := inverseRows.getD i.val 0
  ((SparseColumns.columns.getD j.val []).map fun p =>
    ((row >>> (12 * p.1)) % 4096) * p.2).sum

theorem sparse_value_eq_dense (i j : Fin 172) :
    sparseValue i j = denseValue i j := by
  unfold sparseValue denseValue
  rw [SparseColumns.column_binding]
  unfold SparseColumns.originalColumn
  exact SparseColumns.sum_filterMap_zero (List.range 172)
    (naturalEntry inverseRows i.val)
    (fun k => SparseColumns.digit k j.val)

/-- Public evaluator; its value is always the original full natural sum. -/
def value (i j : Fin 172) : Nat := sparseValue i j

theorem value_eq_dense (i j : Fin 172) :
    value i j = denseValue i j := sparse_value_eq_dense i j

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
