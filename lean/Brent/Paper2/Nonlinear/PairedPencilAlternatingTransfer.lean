import Brent.Paper2.Nonlinear.PairedPencilFactorization
import Brent.Paper2.Nonlinear.PfaffianAdjugate

/-! Alternating transfer through the two paired pencil frames.
The formulas retain the frame volume and energy, including where either
vanishes. The original physical frame satisfies p = r v definitionally. -/
namespace Brent.Paper2.Nonlinear.EvenPencilFrame
variable {K : Type*} [CommRing K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def leftEntries (f : Data K) : Fin 6 → K :=
  ![0,f.t,-f.p,f.p,f.r*f.q,0]

def rightEntries (f : Data K) : Fin 6 → K :=
  ![-4*f.r*f.s*f.scale,2*f.c,-2*f.r*f.a,-2*f.r*f.b,-2*f.r*f.d,f.r]

def transfer (f : Data K) : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,0,2;
     0,0,-2*f.r,0;
     0,-1,0,0;
     f.r,0,0,0]

theorem right_alternating_binding (f : Data K) :
    SkewProduct.skew (rightEntries f) = transfer f * rightFrame f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightEntries,transfer,rightFrame,SkewProduct.skew,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_four] <;> ring

theorem right_cofactor_transfer (f : Data K) :
    PfaffianAdjugate.adj (rightEntries f) = rightCofactor f * transfer f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightEntries,transfer,rightCofactor,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_four] <;> ring

theorem right_frame_reciprocal (f : Data K) :
    rightFrame f * rightCofactor f =
      (2*energy f) • (1 : Matrix (Fin 4) (Fin 4) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightFrame,rightCofactor,energy,Matrix.mul_apply,Matrix.one_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.vecMul,dotProduct,Fin.sum_univ_four] <;> ring

theorem left_pf (f : Data K) (h : f.p=f.r*f.v) :
    SkewProduct.pf (leftEntries f) = -f.r*volume f := by
  simp [leftEntries,SkewProduct.pf,volume,h]
  ring

theorem right_pf (f : Data K) :
    SkewProduct.pf (rightEntries f) = 4*f.r*energy f := by
  simp [rightEntries,SkewProduct.pf,energy]
  ring

theorem left_frame_transfer (f : Data K) (h : f.p=f.r*f.v) :
    SkewProduct.skew (leftEntries f) * leftFrame f =
      volume f •
        (Matrix.diagonal (![-1,1,-1,1] : Fin 4 → K) * transfer f) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftEntries,leftFrame,transfer,SkewProduct.skew,volume,h,
      Matrix.mul_apply,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,
      Matrix.vecMul,dotProduct,Fin.sum_univ_four] <;> ring

private theorem transfer_diagonal (f : Data K) (x y P Q : K) :
    (Matrix.diagonal (![-1,1,-1,1] : Fin 4 → K) * transfer f) *
        Matrix.diagonal (![x,y,P,Q] : Fin 4 → K) =
      Matrix.diagonal (![-Q,P,-y,x] : Fin 4 → K) * transfer f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.vecMul,dotProduct,Fin.sum_univ_four] <;> ring

theorem left_pencil_transfer (f : Data K) (h : f.p=f.r*f.v) (x y P Q : K) :
    SkewProduct.skew (leftEntries f) * Matrix.of (matrix f x y P Q) =
      volume f •
        (Matrix.diagonal (![-Q,P,-y,x] : Fin 4 → K) *
          SkewProduct.skew (rightEntries f)) := by
  rw [matrix_factor]
  calc
    _ = (SkewProduct.skew (leftEntries f) * leftFrame f) *
        Matrix.diagonal (![x,y,P,Q] : Fin 4 → K) * rightFrame f := by
      simp only [Matrix.mul_assoc]
    _ = volume f •
        ((Matrix.diagonal (![-1,1,-1,1] : Fin 4 → K) * transfer f) *
          Matrix.diagonal (![x,y,P,Q] : Fin 4 → K) * rightFrame f) := by
      rw [left_frame_transfer f h]
      simp only [Matrix.smul_mul]
    _ = _ := by
      rw [transfer_diagonal,Matrix.mul_assoc,← right_alternating_binding]

theorem right_pencil_transfer (f : Data K) (x y P Q : K) :
    Matrix.of (matrix f x y P Q) * PfaffianAdjugate.adj (rightEntries f) =
      (2*energy f) •
        (leftFrame f * Matrix.diagonal (![x,y,P,Q] : Fin 4 → K) * transfer f) := by
  rw [matrix_factor,right_cofactor_transfer]
  calc
    _ = (leftFrame f * Matrix.diagonal (![x,y,P,Q] : Fin 4 → K)) *
        (rightFrame f * rightCofactor f) * transfer f := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [right_frame_reciprocal]
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

end Brent.Paper2.Nonlinear.EvenPencilFrame
