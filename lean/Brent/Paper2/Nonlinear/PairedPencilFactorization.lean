import Brent.Paper2.Nonlinear.EvenPencilFrame
import Brent.Paper2.Nonlinear.SmallDet
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! An explicit two-sided frame for the paired pencil. Both frame
adjugates have a visible scalar factor, so the full adjugate factors
without cancelling the frame volume or energy. -/
namespace Brent.Paper2.Nonlinear.EvenPencilFrame
variable {K : Type*} [CommRing K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leftFrame (f : Data K) : Matrix (Fin 4) (Fin 4) K :=
  !![f.p,-f.q,0,0;
     -f.t,-f.v,0,0;
     0,0,-2*f.p,-2*f.q;
     0,0,-2*f.t,2*f.v]

def rightFrame (f : Data K) : Matrix (Fin 4) (Fin 4) K :=
  !![2*f.a,2*f.d,-1,0;
     2*f.c,-2*f.r*f.b,0,-f.r;
     -2*f.s*f.scale,0,f.b,f.d;
     0,-2*f.r*f.s*f.scale,f.c,-f.r*f.a]

def leftCofactor (f : Data K) : Matrix (Fin 4) (Fin 4) K :=
  !![4*f.v,-4*f.q,0,0;
     -4*f.t,-4*f.p,0,0;
     0,0,-2*f.v,-2*f.q;
     0,0,-2*f.t,2*f.p]

def rightCofactor (f : Data K) : Matrix (Fin 4) (Fin 4) K :=
  !![f.r*f.b,f.d,f.r,0;
     f.c,-f.a,0,1;
     2*f.r*f.s*f.scale,0,2*f.r*f.a,2*f.d;
     0,2*f.s*f.scale,2*f.c,-2*f.b]

/-- All four pencil directions occur in one diagonal matrix. -/
theorem matrix_factor (f : Data K) (x y P Q : K) :
    Matrix.of (matrix f x y P Q) =
      leftFrame f * Matrix.diagonal (![x,y,P,Q] : Fin 4 → K) * rightFrame f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix,leftFrame,rightFrame,Matrix.mul_apply,Matrix.mul_diagonal,
      Matrix.vecMul,dotProduct,Fin.sum_univ_four] <;> ring

theorem leftFrame_det (f : Data K) :
    (leftFrame f).det = 4*(volume f)^2 := by
  rw [← SmallDet.det4_eq]
  simp [leftFrame,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_four,Fin.succAbove,Fin.succ,Fin.castSucc]
  dsimp only [volume]
  ring

theorem rightFrame_det (f : Data K) :
    (rightFrame f).det = 4*(energy f)^2 := by
  rw [← SmallDet.det4_eq]
  simp [rightFrame,SmallDet.det4,SmallDet.det3,Matrix.submatrix_apply,
    Fin.sum_univ_four,Fin.succAbove,Fin.succ,Fin.castSucc]
  dsimp only [energy]
  ring

theorem leftFrame_adjugate (f : Data K) :
    (leftFrame f).adjugate = volume f • leftCofactor f := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,← SmallDet.det3_eq]
  fin_cases i <;> fin_cases j <;>
    simp [leftFrame,leftCofactor,volume,SmallDet.det3,Matrix.submatrix_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.succAbove,Fin.succ,Fin.castSucc] <;> ring

theorem rightFrame_adjugate (f : Data K) :
    (rightFrame f).adjugate = (2*energy f) • rightCofactor f := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix,← SmallDet.det3_eq]
  fin_cases i <;> fin_cases j <;>
    simp [rightFrame,rightCofactor,energy,SmallDet.det3,Matrix.submatrix_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.succAbove,Fin.succ,Fin.castSucc] <;> ring

/-- A factorization over every commutative ring, including singular frames. -/
theorem matrix_det (f : Data K) (x y P Q : K) :
    (Matrix.of (matrix f x y P Q)).det =
      16*(volume f)^2*(energy f)^2*x*y*P*Q := by
  rw [matrix_factor,Matrix.det_mul,Matrix.det_mul,
    leftFrame_det,rightFrame_det,Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]
  ring

/-- The explicit adjugate quotient retains both scalar frame factors. -/
theorem matrix_adjugate_factor (f : Data K) (x y P Q : K) :
    (Matrix.of (matrix f x y P Q)).adjugate =
      (2*volume f*energy f) •
        (rightCofactor f *
          (Matrix.diagonal (![x,y,P,Q] : Fin 4 → K)).adjugate * leftCofactor f) := by
  rw [matrix_factor,Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,
    leftFrame_adjugate,rightFrame_adjugate]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
  congr 1
  ring

end Brent.Paper2.Nonlinear.EvenPencilFrame
