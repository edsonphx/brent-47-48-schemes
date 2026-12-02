import Brent.Paper2.Residual.ActualAnchorPhysicalMinorPackedRows
/-! Natural arithmetic for independently checkable physical-minor product rows.
This module uses a shared core-only provider for the exact original packed rows.
The original public definitions and mathematical bindings are preserved. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct

def naturalEntry (rows : Array Nat) (i j : Nat) : Nat :=
  (rows.getD i 0 >>> (12 * j)) % 4096

def minorRows : Array Nat := PackedRows.minorRows

def inverseRows : Array Nat := PackedRows.inverseRows

def value (i j : Fin 172) : Nat :=
  ((List.range 172).map fun k =>
    naturalEntry inverseRows i.val k * naturalEntry minorRows k j.val).sum

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalProduct
