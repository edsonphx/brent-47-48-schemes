import Brent.Paper2.Nonlinear.AdjugatePencilGauge
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Transfer adjugate coefficients across a retained source scalar.
The zero case is discharged from an explicit vanishing certificate,
so cancellation introduces no exclusion on the original source. -/
namespace Brent.Paper2.Nonlinear.Receiving.MatrixAdjugateCoefficientTransfer
open SpectralCofactorSource
variable {K : Type*} [Field K]
local notation "M" => Matrix (Fin 4) (Fin 4) K

private theorem coefficient_smul (a : K) (A B : M) (i : Fin 4) :
    adjCoeff (a • A) (a • B) i=a^3 • adjCoeff A B i := by
  have hI : adj4 (1 : M)=1 := by
    rw [adj4_eq_adjugate,Matrix.adjugate_one]
  simpa only [one_mul,mul_one,hI] using adjCoeff_gauge a (1 : M) (1 : M) A B i

private theorem cancel_source_scalar (u a : K) (X Y : M)
    (h : u^3 • Y=(a*u) • X) (hzero : u=0 → X=0) :
    a • X=u^2 • Y := by
  by_cases hu : u=0
  · simp [hu,hzero hu]
  · ext i j
    have he := congrArg (fun Z : M => Z i j) h
    simp only [Matrix.smul_apply,smul_eq_mul] at he
    change a*X i j=u^2*Y i j
    apply mul_left_cancel₀ hu
    calc
      u*(a*X i j)=(a*u)*X i j := by ring
      _=u^3*Y i j := he.symm
      _=u*(u^2*Y i j) := by ring

theorem left_transfer (P Q O C A B : M) (u a : K) (i : Fin 4)
    (hO : adj4 O=(a*u) • C)
    (hP : O*P=u • A) (hQ : O*Q=u • B)
    (hzero : u=0 → adjCoeff P Q i=0) :
    a • (adjCoeff P Q i*C)=u^2 • adjCoeff A B i := by
  have hI : adj4 (1 : M)=1 := by
    rw [adj4_eq_adjugate,Matrix.adjugate_one]
  have h := adjCoeff_gauge (1 : K) O (1 : M) P Q i
  simp only [one_smul,one_pow,mul_one,hI,one_mul] at h
  rw [hP,hQ,coefficient_smul,hO,Matrix.mul_smul] at h
  apply cancel_source_scalar u a _ _ h
  intro hz
  rw [hzero hz,zero_mul]

theorem right_transfer (P Q O Z A B : M) (u b : K) (i : Fin 4)
    (hO : adj4 O=(b*u) • Z)
    (hP : P*O=u • A) (hQ : Q*O=u • B)
    (hzero : u=0 → adjCoeff P Q i=0) :
    b • (Z*adjCoeff P Q i)=u^2 • adjCoeff A B i := by
  have hI : adj4 (1 : M)=1 := by
    rw [adj4_eq_adjugate,Matrix.adjugate_one]
  have h := adjCoeff_gauge (1 : K) (1 : M) O P Q i
  simp only [one_smul,one_pow,mul_one,hI,one_mul] at h
  rw [hP,hQ,coefficient_smul,hO,Matrix.smul_mul] at h
  apply cancel_source_scalar u b _ _ h
  intro hz
  rw [hzero hz,mul_zero]

/-- Two quadratic scalar transfers yield the fourth source factor
in the original bilinear cofactor trace. -/
theorem trace_product_of_transfers (X Y U V C Z : M) (a b u : K)
    (hZ : Z.transpose= -Z)
    (hL : a • (X*C)=u^2 • U)
    (hR : b • (Z*Y)=u^2 • V) :
    (a*b)*Matrix.trace (X*C*Y.transpose*Z)=
      -u^4*Matrix.trace (U*V.transpose) := by
  have ht : b • (Y.transpose*Z)= -(u^2 • V.transpose) := by
    apply neg_eq_iff_eq_neg.mp
    simpa only [Matrix.transpose_smul,Matrix.transpose_mul,hZ,
      Matrix.mul_neg,smul_neg] using congrArg Matrix.transpose hR
  calc
    _=Matrix.trace ((a • (X*C))*(b • (Y.transpose*Z))) := by
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        Matrix.trace_smul,smul_eq_mul,Matrix.mul_assoc]
      ring
    _=Matrix.trace ((u^2 • U)*(-(u^2 • V.transpose))) := by rw [hL,ht]
    _= -u^4*Matrix.trace (U*V.transpose) := by
      simp only [mul_neg,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
        Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul]
      ring

end Brent.Paper2.Nonlinear.Receiving.MatrixAdjugateCoefficientTransfer
