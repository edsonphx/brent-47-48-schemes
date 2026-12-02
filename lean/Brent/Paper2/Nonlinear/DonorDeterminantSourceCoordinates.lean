import Brent.Paper2.Nonlinear.DonorDeterminantSourceData
import Brent.Paper2.Nonlinear.ReducedEvenPencil

/-! The source coefficient table binds to the original reduced donor
matrices before any graph variable or formal root is substituted. -/
namespace Brent.Paper2.Nonlinear.DonorDeterminantSourceCoordinates
open PhysicalSource DonorPolynomial DonorDeterminantSourceData
variable {K : Type*} [Field K] [CharZero K]

def features (p : Base K) (t : K) : Fin 11 → K :=
  let M := smallH0 p+t • smallH1 p
  let u := (p.s+p.r)*(p.s*p.r+1)
  ![u^2,u*M 0 0,u*M 1 1,u*M 2 2,u*M 3 3,
    SmallDet.principal2 M 0 1,SmallDet.principal2 M 0 2,
    SmallDet.principal2 M 0 3,SmallDet.principal2 M 1 2,
    SmallDet.principal2 M 1 3,SmallDet.principal2 M 2 3]

theorem mixing_square_expansion (p : Base K) (t : K) :
    features p t 0 =
      evaluation (coefficients p.A p.T t 0) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem diagonal_zero_expansion (p : Base K) (t : K) :
    features p t 1 =
      evaluation (coefficients p.A p.T t 1) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem diagonal_one_expansion (p : Base K) (t : K) :
    features p t 2 =
      evaluation (coefficients p.A p.T t 2) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem diagonal_two_expansion (p : Base K) (t : K) :
    features p t 3 =
      evaluation (coefficients p.A p.T t 3) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem diagonal_three_expansion (p : Base K) (t : K) :
    features p t 4 =
      evaluation (coefficients p.A p.T t 4) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem minor_zero_one_expansion (p : Base K) (t : K) :
    features p t 5 =
      evaluation (coefficients p.A p.T t 5) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem minor_zero_two_expansion (p : Base K) (t : K) :
    features p t 6 =
      evaluation (coefficients p.A p.T t 6) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem minor_zero_three_expansion (p : Base K) (t : K) :
    features p t 7 =
      evaluation (coefficients p.A p.T t 7) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem minor_one_two_expansion (p : Base K) (t : K) :
    features p t 8 =
      evaluation (coefficients p.A p.T t 8) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem minor_one_three_expansion (p : Base K) (t : K) :
    features p t 9 =
      evaluation (coefficients p.A p.T t 9) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem minor_two_three_expansion (p : Base K) (t : K) :
    features p t 10 =
      evaluation (coefficients p.A p.T t 10) p.s p.r := by
  simp [features,coefficients,evaluation,smallH0,smallH1,
    SmallDet.principal2,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> ring

theorem features_expansion (p : Base K) (t : K) (i : Fin 11) :
    features p t i = evaluation (coefficients p.A p.T t i) p.s p.r := by
  fin_cases i
  · exact mixing_square_expansion p t
  · exact diagonal_zero_expansion p t
  · exact diagonal_one_expansion p t
  · exact diagonal_two_expansion p t
  · exact diagonal_three_expansion p t
  · exact minor_zero_one_expansion p t
  · exact minor_zero_two_expansion p t
  · exact minor_zero_three_expansion p t
  · exact minor_one_two_expansion p t
  · exact minor_one_three_expansion p t
  · exact minor_two_three_expansion p t

end Brent.Paper2.Nonlinear.DonorDeterminantSourceCoordinates
