import Brent.Paper2.Nonlinear.ReducedEvenPencil
import Brent.Paper2.Spectral.CanonicalTargets

/-! A factored rank-one adjugate for the original reduced even reference.
These certificates keep all four source parameters independent. -/
namespace Brent.Paper2.Nonlinear.DonorReferenceCofactors
open PhysicalSource DonorPolynomial
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def scale (b : Base K) : K :=
  8*b.A*b.T*(b.A-b.T)*(b.T+1)*((b.s+b.r)*(b.s*b.r+1))^2

def rightKernel (b : Base K) : Fin 4 → K :=
  ![b.r*(b.A+b.T*b.s),b.s*(b.T*b.r+1),
    2*b.r*b.s*(b.A+1)*k b,0]

def leftKernel (b : Base K) : Fin 4 → K := ![1-b.s,b.r+1,0,0]

private theorem cofactor_0_0 (b : Base K) :
    adj4 (smallH1 b) 0 0 = scale b*rightKernel b 0*leftKernel b 0 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_0_1 (b : Base K) :
    adj4 (smallH1 b) 0 1 = scale b*rightKernel b 0*leftKernel b 1 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_0_2 (b : Base K) :
    adj4 (smallH1 b) 0 2 = scale b*rightKernel b 0*leftKernel b 2 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_0_3 (b : Base K) :
    adj4 (smallH1 b) 0 3 = scale b*rightKernel b 0*leftKernel b 3 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_1_0 (b : Base K) :
    adj4 (smallH1 b) 1 0 = scale b*rightKernel b 1*leftKernel b 0 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_1_1 (b : Base K) :
    adj4 (smallH1 b) 1 1 = scale b*rightKernel b 1*leftKernel b 1 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_1_2 (b : Base K) :
    adj4 (smallH1 b) 1 2 = scale b*rightKernel b 1*leftKernel b 2 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_1_3 (b : Base K) :
    adj4 (smallH1 b) 1 3 = scale b*rightKernel b 1*leftKernel b 3 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_2_0 (b : Base K) :
    adj4 (smallH1 b) 2 0 = scale b*rightKernel b 2*leftKernel b 0 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_2_1 (b : Base K) :
    adj4 (smallH1 b) 2 1 = scale b*rightKernel b 2*leftKernel b 1 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_2_2 (b : Base K) :
    adj4 (smallH1 b) 2 2 = scale b*rightKernel b 2*leftKernel b 2 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_2_3 (b : Base K) :
    adj4 (smallH1 b) 2 3 = scale b*rightKernel b 2*leftKernel b 3 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_3_0 (b : Base K) :
    adj4 (smallH1 b) 3 0 = scale b*rightKernel b 3*leftKernel b 0 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_3_1 (b : Base K) :
    adj4 (smallH1 b) 3 1 = scale b*rightKernel b 3*leftKernel b 1 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_3_2 (b : Base K) :
    adj4 (smallH1 b) 3 2 = scale b*rightKernel b 3*leftKernel b 2 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

private theorem cofactor_3_3 (b : Base K) :
    adj4 (smallH1 b) 3 3 = scale b*rightKernel b 3*leftKernel b 3 := by
  simp only [adj4,SmallDet.det4,Fin.sum_univ_succ]
  simp [SmallDet.det3,smallH1,scale,rightKernel,leftKernel,k,
    Matrix.submatrix_apply,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- The source reference adjugate is a scalar times one outer product. -/
theorem reference_adjugate (b : Base K) :
    (smallH1 b).adjugate = scale b • Matrix.vecMulVec (rightKernel b) (leftKernel b) := by
  rw [← adj4_eq]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_0_0 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_0_1 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_0_2 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_0_3 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_1_0 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_1_1 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_1_2 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_1_3 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_2_0 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_2_1 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_2_2 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_2_3 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_3_0 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_3_1 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_3_2 b
  · simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,← mul_assoc] using cofactor_3_3 b

/-- Entry form of the factored source cofactor identity. -/
theorem reference_cofactor (b : Base K) (i j : Fin 4) :
    adj4 (smallH1 b) i j=scale b*rightKernel b i*leftKernel b j := by
  rw [adj4_eq,reference_adjugate]
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,mul_assoc]

end Brent.Paper2.Nonlinear.DonorReferenceCofactors
