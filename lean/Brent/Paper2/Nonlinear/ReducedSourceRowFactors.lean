import Brent.Paper2.Nonlinear.ReducedSourcePairing

/-! The two original contracted source rows share the same alternating shape.
Their remaining dependence is multiplication by diagonal matrices. Keeping
these factors unexpanded separates source coordinates from graph coordinates
in the original receiving pencil calculation. -/

namespace Brent.Paper2.Nonlinear.ReducedSourcePairing
open PhysicalSource

variable {K : Type*} [Field K] [CharZero K]

def rowDiagonal (b : Base K) (h : Fin 2) : Fin 4 → K :=
  if h = 0 then ![-b.A * (b.T + 1), b.A - b.T, 0, 1]
  else ![b.A - b.T, b.T + 1, -1, 0]

theorem row0_shape (b : Base K) :
    row0 b = shape b * Matrix.diagonal (rowDiagonal b 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row0, shape, rowDiagonal, SkewProduct.skew, Matrix.mul_diagonal] <;>
      ring <;> simp

theorem row1_shape (b : Base K) :
    row1 b = shape b * Matrix.diagonal (rowDiagonal b 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [row1, shape, rowDiagonal, SkewProduct.skew, Matrix.mul_diagonal] <;> ring

theorem shape_transpose (b : Base K) : (shape b).transpose = -shape b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [shape, SkewProduct.skew, Matrix.transpose_apply, Matrix.neg_apply]

end Brent.Paper2.Nonlinear.ReducedSourcePairing
