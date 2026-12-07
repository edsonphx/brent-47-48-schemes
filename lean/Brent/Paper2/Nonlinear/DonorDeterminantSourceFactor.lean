import Brent.Paper2.Nonlinear.WeightedSourceDeterminant
import Brent.Paper2.Nonlinear.DonorDeterminantSourceCoordinates

/-! The original source pencil supplies every cofactor condition of
the square-factor lemma without any parameter exclusion. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantSourceFactor
open PhysicalSource DonorPolynomial WeightedDiagonalDeterminant
open DonorDeterminantQuotientData
variable {K : Type*} [Field K] [CharZero K]

theorem pencil_determinant (p : Base K) (t : K) :
    (smallH0 p+t • smallH1 p).det =
      16*p.A^2*p.T^2*((p.s+p.r)*(p.s*p.r+1))^4*t*
        (p.A-p.T+(p.T+1)*t)*(p.A*(p.T+1)-(p.A-p.T)*t) := by
  have h := PhysicalSource.reduced_even_factor p 1 t
  simp only [one_smul] at h
  rw [h,Matrix.det_mul,Matrix.det_mul,PhysicalSource.evenRowDirections_det,
    Matrix.det_diagonal,PhysicalSource.evenPencilCore_det]
  simp [Fin.prod_univ_succ] <;> ring

theorem cofactor_zero (p : Base K) (t : K) :
    principal3 (smallH0 p+t • smallH1 p) 0 =
      4*p.A*p.T*((p.s+p.r)*(p.s*p.r+1))^2*(p.A-p.T+(p.T+1)*t)*(p.A*(p.T+1)-(p.A-p.T)*t)*
        (smallH0 p+t • smallH1 p) 1 1 := by
  simp [principal3,SmallDet.det3,smallH0,smallH1,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem cofactor_one (p : Base K) (t : K) :
    principal3 (smallH0 p+t • smallH1 p) 1 =
      4*p.A*p.T*((p.s+p.r)*(p.s*p.r+1))^2*(p.A-p.T+(p.T+1)*t)*(p.A*(p.T+1)-(p.A-p.T)*t)*
        (smallH0 p+t • smallH1 p) 0 0 := by
  simp [principal3,SmallDet.det3,smallH0,smallH1,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem cofactor_two (p : Base K) (t : K) :
    principal3 (smallH0 p+t • smallH1 p) 2 =
      4*p.A*p.T*((p.s+p.r)*(p.s*p.r+1))^2*t*
        (smallH0 p+t • smallH1 p) 3 3 := by
  simp [principal3,SmallDet.det3,smallH0,smallH1,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem cofactor_three (p : Base K) (t : K) :
    principal3 (smallH0 p+t • smallH1 p) 3 =
      4*p.A*p.T*((p.s+p.r)*(p.s*p.r+1))^2*t*
        (smallH0 p+t • smallH1 p) 2 2 := by
  simp [principal3,SmallDet.det3,smallH0,smallH1,
    Matrix.submatrix_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem weighted_determinant_factor (p : Base K) (t : K) (w d : Fin 4 → K) :
    (shifted (smallH0 p+t • smallH1 p) w
      (fun i => ((p.s+p.r)*(p.s*p.r+1))*d i)).det =
      ((p.s+p.r)*(p.s*p.r+1))^2*
        contraction (weights p.A p.T t w d)
          (DonorDeterminantSourceCoordinates.features p t) := by
  simpa only [DonorDeterminantSourceCoordinates.features] using
    WeightedSourceDeterminant.det_factor p.A p.T t
      ((p.s+p.r)*(p.s*p.r+1)) (smallH0 p+t • smallH1 p) w d
      (pencil_determinant p t) (cofactor_zero p t) (cofactor_one p t)
      (cofactor_two p t) (cofactor_three p t)

theorem weighted_source_expansion (p : Base K) (t : K) (w d : Fin 4 → K) :
    (shifted (smallH0 p+t • smallH1 p) w
      (fun i => ((p.s+p.r)*(p.s*p.r+1))*d i)).det =
      ((p.s+p.r)*(p.s*p.r+1))^2*
        DonorDeterminantSourceData.evaluation
          (sourceCoefficients p.A p.T t w d) p.s p.r := by
  rw [weighted_determinant_factor]
  have hf : DonorDeterminantSourceCoordinates.features p t =
      fun i => DonorDeterminantSourceData.evaluation
        (DonorDeterminantSourceData.coefficients p.A p.T t i) p.s p.r :=
    funext (DonorDeterminantSourceCoordinates.features_expansion p t)
  rw [hf]
  exact congrArg (fun q : K => ((p.s+p.r)*(p.s*p.r+1))^2*q)
    (evaluation_contraction (weights p.A p.T t w d)
      (DonorDeterminantSourceData.coefficients p.A p.T t) p.s p.r)

end Brent.Paper2.Nonlinear.DonorDeterminantSourceFactor
