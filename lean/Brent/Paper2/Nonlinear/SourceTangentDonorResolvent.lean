import Brent.Paper2.Nonlinear.SourceTangentPencilProducts
import Brent.Paper2.Nonlinear.SourceTangentWeightedBinding

/-! Specialize the polynomial tangent resolvent coefficients to the original
physical donor reference. The only unit used here is that original donor
reference; no receiving determinant, eta, or weighted source determinant is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
open PhysicalSource SourceTangentAtZero
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false

theorem row_donor_reference (b : Base K) (u : UnitOpen b)
    (hd : (donor b 1).det ≠ 0) :
    row b 0=row b 1*(donor b 0*inv (donor b 1)) := by
  calc
    _ = (row b 0*donor b 1)*inv (donor b 1) := by
      rw [mul_assoc, inv_right _ hd, mul_one]
    _ = (row b 1*donor b 0)*inv (donor b 1) := by
      rw [cross_row_swap b u]
    _ = _ := by rw [mul_assoc]

theorem adjugate2_row1_donor (b : Base K) (u : UnitOpen b)
    (hd : (donor b 1).det ≠ 0) :
    adjugate2 b*row b 1 =
      pfaffianCoefficient b 3 • (1 : M4 (K := K))-
        pfaffianCoefficient b 4 • (donor b 0*inv (donor b 1)) :=
  adjugate2_row1_polynomial b _ (row_donor_reference b u hd)

theorem adjugate1_row1_donor (b : Base K) (u : UnitOpen b)
    (hd : (donor b 1).det ≠ 0) :
    adjugate1 b*row b 1 =
      pfaffianCoefficient b 2 • (1 : M4 (K := K))-
        pfaffianCoefficient b 3 • (donor b 0*inv (donor b 1))+
        pfaffianCoefficient b 4 • (donor b 0*inv (donor b 1))^2 :=
  adjugate1_row1_polynomial b _ (row_donor_reference b u hd)

theorem adjugate0_row1_donor (b : Base K) (u : UnitOpen b)
    (hd : (donor b 1).det ≠ 0) :
    adjugate0 b*row b 1 =
      pfaffianCoefficient b 1 • (1 : M4 (K := K))-
        pfaffianCoefficient b 2 • (donor b 0*inv (donor b 1))+
        pfaffianCoefficient b 3 • (donor b 0*inv (donor b 1))^2-
        pfaffianCoefficient b 4 • (donor b 0*inv (donor b 1))^3 :=
  adjugate0_row1_polynomial b _ (row_donor_reference b u hd)

theorem donor_operator_quartic (b : Base K) (u : UnitOpen b)
    (hd : (donor b 1).det ≠ 0) :
    pfaffianCoefficient b 0 • (1 : M4 (K := K))-
      pfaffianCoefficient b 1 • (donor b 0*inv (donor b 1))+
      pfaffianCoefficient b 2 • (donor b 0*inv (donor b 1))^2-
      pfaffianCoefficient b 3 • (donor b 0*inv (donor b 1))^3+
      pfaffianCoefficient b 4 • (donor b 0*inv (donor b 1))^4=0 :=
  row_operator_quartic b _ (row_donor_reference b u hd)

/-- The weighted resolvent needs only the donor shift inverse.
The receiving pencil is allowed to be singular. -/
theorem weighted_donor_resolvent (b : Base K) (u : UnitOpen b)
    (hd : (donor b 1).det ≠ 0) (x : K)
    (hx : (donor b 0*inv (donor b 1)+x • (1 : M4 (K := K))).det ≠ 0) :
    ((receiver b 0+x • receiver b 1)*SourceTangentAtZero.adj
      ((receiver b 0+x • receiver b 1).transpose*omega b*
        (receiver b 0+x • receiver b 1)))*row b 1 =
      (pfaffianCoefficient b 0+x*pfaffianCoefficient b 1+
        x^2*pfaffianCoefficient b 2+x^3*pfaffianCoefficient b 3+
        x^4*pfaffianCoefficient b 4) •
          inv (donor b 0*inv (donor b 1)+x • (1 : M4 (K := K))) := by
  let X := donor b 0*inv (donor b 1)
  let S := X+x • (1 : M4 (K := K))
  have hr : row b 0+x • row b 1=row b 1*S := by
    rw [row_donor_reference b u hd]
    simp only [S, X, Matrix.mul_add, Matrix.mul_smul, mul_one]
  have hp := adjugate_pencil_product b x
  rw [adjugate_pencil_binding, hr, ← mul_assoc] at hp
  have h := congrArg (fun M : M4 (K := K) => M*inv S) hp
  simp only [mul_assoc, inv_right S hx, mul_one,
    Matrix.smul_mul, one_mul] at h
  simpa only [mul_assoc] using h

end Brent.Paper2.Nonlinear.Receiving.SourceTangentRemainder
