import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Brent.Paper2.Nonlinear.PairedPencilFactorization

/-! Two-sided factorization of the original reduced physical source.
The existing physical frame supplies its volume and energy. In
particular, the source adjugate contains the square of their common
factor even on the divisor where that factor vanishes. -/
namespace Brent.Paper2.Nonlinear.PhysicalSource
open DonorPolynomial
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def evenPencilDirections (b : Base K) (x y : K) : Fin 4 → K :=
  ![x,y,(b.A-b.T)*x+(b.T+1)*y,b.A*(b.T+1)*x-(b.A-b.T)*y]

/-- Reuse the original row factor and its already bound physical core. -/
theorem reduced_even_paired_frame (b : Base K) (x y : K) :
    x • smallH0 b+y • smallH1 b =
      Matrix.of (EvenPencilFrame.matrix (evenPencilFrame b) x y
        ((b.A-b.T)*x+(b.T+1)*y) (b.A*(b.T+1)*x-(b.A-b.T)*y)) := by
  rw [reduced_even_factor,evenPencilCore_frame]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenRowDirections,EvenPencilFrame.core,EvenPencilFrame.matrix,
      evenPencilFrame,k,Matrix.mul_apply,Matrix.mul_diagonal,
      Matrix.vecMul,dotProduct,Fin.sum_univ_four] <;> ring

theorem reduced_even_two_sided (b : Base K) (x y : K) :
    x • smallH0 b+y • smallH1 b =
      EvenPencilFrame.leftFrame (evenPencilFrame b) *
        Matrix.diagonal (evenPencilDirections b x y) *
          EvenPencilFrame.rightFrame (evenPencilFrame b) := by
  simpa only [evenPencilDirections] using
    (reduced_even_paired_frame b x y).trans
      (EvenPencilFrame.matrix_factor (evenPencilFrame b) x y
        ((b.A-b.T)*x+(b.T+1)*y) (b.A*(b.T+1)*x-(b.A-b.T)*y))

theorem evenLeftFrame_det (b : Base K) :
    (EvenPencilFrame.leftFrame (evenPencilFrame b)).det =
      4*((b.s+b.r)*(b.s*b.r+1))^2 := by
  rw [EvenPencilFrame.leftFrame_det,evenPencilFrame_volume]

theorem evenRightFrame_det (b : Base K) :
    (EvenPencilFrame.rightFrame (evenPencilFrame b)).det =
      4*b.A^2*b.T^2*((b.s+b.r)*(b.s*b.r+1))^2 := by
  rw [EvenPencilFrame.rightFrame_det,evenPencilFrame_energy]
  ring

def evenAdjugateQuotient (b : Base K) (x y : K) : M4 (K := K) :=
  (2*b.A*b.T) •
    (EvenPencilFrame.rightCofactor (evenPencilFrame b) *
      (Matrix.diagonal (evenPencilDirections b x y)).adjugate *
        EvenPencilFrame.leftCofactor (evenPencilFrame b))

/-- Explicit polynomial reconstruction of the original source adjugate.
No inverse of the common factor is introduced. -/
theorem reduced_even_adjugate_factor (b : Base K) (x y : K) :
    (x • smallH0 b+y • smallH1 b).adjugate =
      ((b.s+b.r)*(b.s*b.r+1))^2 • evenAdjugateQuotient b x y := by
  rw [reduced_even_paired_frame,EvenPencilFrame.matrix_adjugate_factor,
    evenPencilFrame_volume,evenPencilFrame_energy]
  simp only [evenAdjugateQuotient,evenPencilDirections,smul_smul]
  congr 1
  ring

end Brent.Paper2.Nonlinear.PhysicalSource
