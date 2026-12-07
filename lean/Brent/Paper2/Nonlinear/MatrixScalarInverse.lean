import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! A scalar right inverse with a regular scalar is already two-sided.
The determinant supplies cancellation for the reference matrix over an
arbitrary commutative ring, without a field or unit assumption. -/
namespace Brent.Paper2.Nonlinear.MatrixScalarInverse

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Clearing by the determinant power gives the reverse product even
when the scalar is a zero divisor. -/
theorem weighted_reverse_product (H J : Matrix ι ι R) (q : R)
    (hHJ : H*J=q • (1 : Matrix ι ι R)) :
    q^(Fintype.card ι) • (J*H)=q^(Fintype.card ι+1) • (1 : Matrix ι ι R) := by
  have hd : H.det*J.det=q^(Fintype.card ι) := by
    have he := congrArg Matrix.det hHJ
    simpa only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] using he
  have ha : H.det • J=q • H.adjugate := by
    calc
      _ = (H.adjugate*H)*J := by rw [Matrix.adjugate_mul,Matrix.smul_mul,one_mul]
      _ = H.adjugate*(H*J) := by rw [mul_assoc]
      _ = _ := by rw [hHJ,Matrix.mul_smul,mul_one]
  have he := congrArg (fun M : Matrix ι ι R => M*H) ha
  change (H.det • J)*H=(q • H.adjugate)*H at he
  simp only [Matrix.smul_mul,Matrix.adjugate_mul,smul_smul] at he
  calc
    _ = (J.det*H.det) • (J*H) := by rw [mul_comm J.det H.det,hd]
    _ = J.det • (H.det • (J*H)) := by rw [smul_smul]
    _ = J.det • ((q*H.det) • (1 : Matrix ι ι R)) := by rw [he]
    _ = (q^(Fintype.card ι)*q) • (1 : Matrix ι ι R) := by
      rw [smul_smul]
      congr 1
      calc
        J.det*(q*H.det) = (H.det*J.det)*q := by ac_rfl
        _ = _ := by rw [hd]
    _ = _ := by rw [pow_succ]

/-- The reference matrix is regular whenever its product with a second
matrix is a regular scalar matrix. -/
theorem reference_regular (H J : Matrix ι ι R) (q : R)
    (hq : IsRegular q) (hHJ : H*J=q • (1 : Matrix ι ι R)) :
    IsRegular H := by
  have hd : H.det*J.det=q^(Fintype.card ι) := by
    have he := congrArg Matrix.det hHJ
    simpa only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,mul_one] using he
  have hr : IsRegular (H.det*J.det) := by
    rw [hd]
    exact IsRegular.pow _ hq
  exact Matrix.isRegular_of_isLeftRegular_det
    ((isRegular_mul_iff.mp hr).1.left)

/-- The reverse scalar inverse identity follows from the forward one;
it need not be supplied as an independent premise. -/
theorem reverse_product (H J : Matrix ι ι R) (q : R)
    (hq : IsRegular q) (hHJ : H*J=q • (1 : Matrix ι ι R)) :
    J*H=q • (1 : Matrix ι ι R) := by
  apply (reference_regular H J q hq hHJ).left
  change H*(J*H)=H*(q • (1 : Matrix ι ι R))
  rw [← mul_assoc,hHJ,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]

end Brent.Paper2.Nonlinear.MatrixScalarInverse
