import Brent.Paper2.Residual.ActualAnchorPhysicalMinorPackedRows
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Mul

/-! Explicit packed tables for a candidate left inverse of the original physical
minor. The table product and its binding to the original Jacobian are separate
kernel proof obligations. Each base-4096 digit is interpreted in ZMod 3943. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate

def naturalEntry (rows : Array Nat) (i j : Nat) : Nat :=
  (rows.getD i 0 >>> (12 * j)) % 4096

def matrixOfRows {n : Nat} (rows : Array Nat) : Matrix (Fin n) (Fin n) (ZMod 3943) :=
  fun i j => (naturalEntry rows i.val j.val : ZMod 3943)

def minorRows : Array Nat := PackedRows.minorRows

def inverseRows : Array Nat := PackedRows.inverseRows

def minorTable : Matrix (Fin 172) (Fin 172) (ZMod 3943) := matrixOfRows minorRows
def leftInverseWitness : Matrix (Fin 172) (Fin 172) (ZMod 3943) := matrixOfRows inverseRows

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate
