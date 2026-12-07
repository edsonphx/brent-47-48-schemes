import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Brent.Paper2.Nonlinear.WeightedDiagonalDeterminant

/-! Exact principal minors of the original reduced even reference.
Only the four independent source parameters occur in these certificates. -/
namespace Brent.Paper2.Nonlinear.DonorReferenceMinors
open PhysicalSource DonorPolynomial WeightedDiagonalDeterminant
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def mixing (b : Base K) : K := (b.s+b.r)*(b.s*b.r+1)

def firstParameter (b : Base K) : K :=
  b.A*b.T*b.r^2*b.s+b.A*b.T*b.r+b.A*b.r+b.A*b.s-
    b.T^2*b.r^2*b.s-b.T^2*b.r*b.s^2-b.T*b.r*b.s^2-b.T*b.s

def secondParameter (b : Base K) : K :=
  (b.A-b.T)*(b.T+1)*mixing b-firstParameter b

def diagonalSum (b : Base K) : Fin 4 → K :=
  ![-4*b.r*b.s*(b.T+1),4*b.r*b.s*(b.A-b.T),0,
    -4*b.r*b.s*(b.A+1)*k b]

theorem diagonal_sum (b : Base K) (i : Fin 4) :
    smallH1 b i i + smallH1 (flip b) i i = diagonalSum b i := by
  fin_cases i <;> simp [smallH1, PhysicalSource.flip, diagonalSum, k] <;> ring

theorem minor_pair_zero_one (b : Base K) :
    SmallDet.principal2 (smallH1 b) 0 1 -
      SmallDet.principal2 (smallH1 (flip b)) 0 1 = 0 := by
  simp [SmallDet.principal2, smallH1, PhysicalSource.flip] <;> ring

theorem minor_pair_zero_two (b : Base K) :
    SmallDet.principal2 (smallH1 b) 0 2 -
      SmallDet.principal2 (smallH1 (flip b)) 0 2 =
      -8*b.r*b.s*(b.T+1)*firstParameter b := by
  simp [SmallDet.principal2, smallH1, PhysicalSource.flip, firstParameter] <;> ring

theorem minor_pair_zero_three (b : Base K) :
    SmallDet.principal2 (smallH1 b) 0 3 -
      SmallDet.principal2 (smallH1 (flip b)) 0 3 =
      -8*b.r*b.s*(b.A-b.T)*secondParameter b := by
  simp [SmallDet.principal2, smallH1, PhysicalSource.flip, secondParameter, firstParameter, mixing] <;> ring

theorem minor_pair_one_two (b : Base K) :
    SmallDet.principal2 (smallH1 b) 1 2 -
      SmallDet.principal2 (smallH1 (flip b)) 1 2 =
      8*b.r*b.s*(b.A-b.T)*firstParameter b := by
  simp [SmallDet.principal2, smallH1, PhysicalSource.flip, firstParameter] <;> ring

theorem minor_pair_one_three (b : Base K) :
    SmallDet.principal2 (smallH1 b) 1 3 -
      SmallDet.principal2 (smallH1 (flip b)) 1 3 =
      -8*b.A*b.r*b.s*(b.T+1)*secondParameter b := by
  simp [SmallDet.principal2, smallH1, PhysicalSource.flip, secondParameter, firstParameter, mixing] <;> ring

theorem minor_pair_two_three (b : Base K) :
    SmallDet.principal2 (smallH1 b) 2 3 -
      SmallDet.principal2 (smallH1 (flip b)) 2 3 =
      -8*b.r*b.s*(b.A+1)*(b.A-b.T)*k b*(b.T+1)*mixing b := by
  simp [SmallDet.principal2, smallH1, PhysicalSource.flip, k, mixing] <;> ring

theorem minor_triple_omit_zero (b : Base K) :
    principal3 (smallH1 b) 0 + principal3 (smallH1 (flip b)) 0 =
      -16*b.A*b.T*b.r*b.s*(b.A-b.T)^2*(b.T+1)*(mixing b)^2 := by
  simp [principal3, SmallDet.det3, smallH1, PhysicalSource.flip, mixing,
    Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ] <;> ring

theorem minor_triple_omit_one (b : Base K) :
    principal3 (smallH1 b) 1 + principal3 (smallH1 (flip b)) 1 =
      16*b.A*b.T*b.r*b.s*(b.A-b.T)*(b.T+1)^2*(mixing b)^2 := by
  simp [principal3, SmallDet.det3, smallH1, PhysicalSource.flip, mixing,
    Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ] <;> ring

theorem minor_triple_omit_two (b : Base K) :
    principal3 (smallH1 b) 2 + principal3 (smallH1 (flip b)) 2 = 0 := by
  simp [principal3, SmallDet.det3, smallH1, PhysicalSource.flip,
    Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ] <;> ring

theorem minor_triple_omit_three (b : Base K) :
    principal3 (smallH1 b) 3 + principal3 (smallH1 (flip b)) 3 = 0 := by
  simp [principal3, SmallDet.det3, smallH1, PhysicalSource.flip,
    Matrix.submatrix_apply, Fin.succAbove, Fin.castSucc, Fin.succ] <;> ring

theorem reference_det_zero (b : Base K) : (smallH1 b).det = 0 := by
  have h := reduced_even_factor b 0 1
  simp only [zero_smul, zero_add, one_smul] at h
  rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

end Brent.Paper2.Nonlinear.DonorReferenceMinors
