import Brent.Paper2.Nonlinear.SmallDet

/-! The determinant of a row-weighted four by four matrix after a
diagonal translation, expressed through its actual principal minors. -/
namespace Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant
open scoped BigOperators
variable {R : Type*} [CommRing R]

def shifted (M : Matrix (Fin 4) (Fin 4) R) (w d : Fin 4 → R) :
    Matrix (Fin 4) (Fin 4) R :=
  fun i j => w i * M i j - if i = j then d i else 0

def principal3 (M : Matrix (Fin 4) (Fin 4) R) (i : Fin 4) : R :=
  SmallDet.det3 (M.submatrix i.succAbove i.succAbove)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem det_shifted (M : Matrix (Fin 4) (Fin 4) R) (w d : Fin 4 → R) :
    (shifted M w d).det =
      w 0*w 1*w 2*w 3*M.det -
      d 0*w 1*w 2*w 3*principal3 M 0 -
      d 1*w 0*w 2*w 3*principal3 M 1 -
      d 2*w 0*w 1*w 3*principal3 M 2 -
      d 3*w 0*w 1*w 2*principal3 M 3 +
      d 0*d 1*w 2*w 3*SmallDet.principal2 M 2 3 +
      d 0*d 2*w 1*w 3*SmallDet.principal2 M 1 3 +
      d 0*d 3*w 1*w 2*SmallDet.principal2 M 1 2 +
      d 1*d 2*w 0*w 3*SmallDet.principal2 M 0 3 +
      d 1*d 3*w 0*w 2*SmallDet.principal2 M 0 2 +
      d 2*d 3*w 0*w 1*SmallDet.principal2 M 0 1 -
      d 1*d 2*d 3*w 0*M 0 0 -
      d 0*d 2*d 3*w 1*M 1 1 -
      d 0*d 1*d 3*w 2*M 2 2 -
      d 0*d 1*d 2*w 3*M 3 3 + d 0*d 1*d 2*d 3 := by
  rw [← SmallDet.det4_eq, ← SmallDet.det4_eq]
  simp [SmallDet.det4, SmallDet.det3, SmallDet.principal2, principal3,
    shifted, Matrix.submatrix_apply, Fin.sum_univ_succ,
    Fin.succAbove, Fin.castSucc, Fin.succ]
  ring

end Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant
