import Brent.Paper2.Residual.ActualAnchorGroups

/-! Exact Schur-complement certificates at the original modular anchor.
These scalar checks are independent of the 172- and 173-dimensional
inverse replays. -/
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
    A.submatrix id schurCols*B*V.submatrix schurRows schurCols*B*A.submatrix schurRows id

theorem schur_minor : schurPivot.det=1629 := by decide +kernel
theorem normal_derivative : schurDerivative normalReceiver 0 2=2831 := by decide +kernel

end Brent.Paper2.Residual.ActualAnchor
