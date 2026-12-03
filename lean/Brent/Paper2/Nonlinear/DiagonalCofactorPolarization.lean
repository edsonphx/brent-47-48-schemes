import Brent.Paper2.Nonlinear.SmallDet
import Brent.Paper2.Nonlinear.QuarticCoefficientSampling

/-! The first diagonal determinant coefficient, extracted by an exact
quartic identity. All identities hold over an arbitrary commutative ring. -/
namespace Brent.Paper2.Nonlinear.DiagonalCofactorPolarization
open scoped BigOperators
open QuarticCoefficientSampling
variable {K : Type*} [CommRing K]

def value (M : Matrix (Fin 4) (Fin 4) K) (e : Fin 4 → K) : K :=
  ∑ i : Fin 4,e i*SmallDet.det3 (M.submatrix i.succAbove i.succAbove)

def translated (M : Matrix (Fin 4) (Fin 4) K) (e : Fin 4 → K) (a : K) :
    Matrix (Fin 4) (Fin 4) K :=
  M+Matrix.diagonal (fun i => a*e i)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem extraction (M : Matrix (Fin 4) (Fin 4) K) (e : Fin 4 → K) :
    linearSample (fun a => (translated M e a).det)=12*value M e := by
  simp only [linearSample,← SmallDet.det4_eq]
  simp [translated,value,SmallDet.det4,SmallDet.det3,
    Matrix.add_apply,Matrix.diagonal_apply,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem value_neg (M : Matrix (Fin 4) (Fin 4) K) (e : Fin 4 → K) :
    value M (fun i => -e i)= -value M e := by
  simp [value]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem value_scale (M : Matrix (Fin 4) (Fin 4) K) (e : Fin 4 → K) (a : K) :
    value (a • M) (fun i => a*e i)=a^4*value M e := by
  simp [value,SmallDet.det3,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
    Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

/-- Opposite diagonal translations give the sum of the two cofactors,
with the sign of the original parity flip retained. -/
theorem paired_extraction (M N : Matrix (Fin 4) (Fin 4) K) (e : Fin 4 → K) :
    linearSample (fun a =>
      (translated M (fun i => -e i) a).det-(translated N e a).det)=
      -12*(value M e+value N e) := by
  rw [linear_sample_sub,extraction,extraction,value_neg]
  ring

end Brent.Paper2.Nonlinear.DiagonalCofactorPolarization
