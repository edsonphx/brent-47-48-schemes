import Brent.Paper2.Residual.ActualAnchorMatrixOperations
import Mathlib.Data.Matrix.Mul

/-! Original selected Schur pivot and Schur derivative at the modular anchor.
Both numerical certificates remain in ActualAnchorSchurComplement. -/
namespace Brent.Paper2.Residual.ActualAnchor

def schurRows : Fin 4 → I := ![4,5,6,7]
def schurCols : Fin 4 → Fin 64 := ![0,1,4,5]

def flatten (t : Slices) : Matrix I (Fin 64) F :=
  fun k l => t k (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)

def schurPivot := (flatten (T 0)).submatrix schurRows schurCols
def schurDerivative (d : Slices) : Matrix I (Fin 64) F :=
  let A := flatten (T 0)
  let V := flatten d
  let B := inverse schurPivot
  V-V.submatrix id schurCols*B*A.submatrix schurRows id-
    A.submatrix id schurCols*B*V.submatrix schurRows id+
    (A.submatrix id schurCols*B : Matrix I (Fin 4) F)*
      V.submatrix schurRows schurCols*B*A.submatrix schurRows id

end Brent.Paper2.Residual.ActualAnchor
