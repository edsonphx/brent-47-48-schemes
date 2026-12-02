import Brent.Paper2.Nonlinear.Agent105MarkedDefectClosure

/-! Agent 102: lower-degree marked polynomial certificate.

The coefficient field K is already the fraction field containing the
actual formal root. Consequently the inverse of the actual reference
is a permissible CONSTANT coefficient in the auxiliary polynomial
variable. The second polynomial block cofactor in Agent105 is not
needed for evaluation at that root. Retain the same 28 columns and
the same cubic, but use only two affine pencils and one cubic cofactor.

The cubic divisibilities themselves are NOT asserted. In particular,
vanishing at the selected formal root does not imply divisibility by
the whole receiving cubic over K.
-/
namespace Brent.Paper2.Nonlinear.Agent138MarkedDivisibility
open scoped BigOperators
open Residual Receiving
open RelativeSourceSubstitution (K)
open ActualReceiverAffine (N cubic)
open ActualReceiverRemainder (M PM ev value iRef iRef_nonzero left
  left_nonzero eval_dvd scalar scalar_nonzero N_value)
open ActualReceiverCyclic (gen cyclic)
open Agent76FinalClosure (slice defect defect3_grade)
open Agent97SquareRows (clearedMatrix clearedMatrix_eval weight weight_nonzero)
open Agent105MarkedDefectClosure (commute_of_other_columns)
noncomputable section

/-- Only one polynomial block adjugate, instead of two. The actual
reference inverse is a constant over the specified coefficient field. -/
def shortPolynomial : PM :=
  clearedMatrix 3 * (inv iRef).map (Polynomial.C : K →+* Polynomial K)

theorem shortPolynomial_eval :
    shortPolynomial.map ev = weight 3 • defect 3 := by
  have hc : ((inv iRef).map (Polynomial.C : K →+* Polynomial K)).map ev =
      inv iRef := by
    ext i j
    simp [Matrix.map_apply,ev]
  rw [shortPolynomial,Matrix.map_mul,hc,clearedMatrix_eval,Matrix.smul_mul]
  rw [mul_assoc,inv_right _ iRef_nonzero,mul_one]

/-- Identical selected columns, now polynomials of degree at most
five rather than eight. No extra determinant or graph assumption. -/
def ShortCertificate : Prop :=
  ∀ i j : Fin 8, j ≠ 0 → (i.val/4+j.val/4)%2 = 0 →
    cubic ∣ shortPolynomial i j

theorem commute_of_short_certificate (h : ShortCertificate) :
    Commute gen (slice 3) := by
  apply commute_of_other_columns gen (slice 3) cyclic
  intro i j hj
  change defect 3 i j = 0
  by_cases hg : (i.val/4+j.val/4)%2 = 0
  · have hv := eval_dvd _ (h i j hj hg)
    have he := congrFun (congrFun shortPolynomial_eval i) j
    change ev (shortPolynomial i j) = weight 3 * defect 3 i j at he
    rw [hv] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (weight_nonzero 3)
  · exact defect3_grade i j hg

/-- The old degree-eight expression is the degree-five expression
times a known matrix polynomial. This is an exact polynomial
identity, not merely an identity after evaluation. -/
theorem normalized_factor :
    Agent105MarkedDefectClosure.normalizedPolynomial =
      shortPolynomial *
        ((iRef.map (Polynomial.C : K →+* Polynomial K) *
          ActualReceiverBlockCertificate.blockAdj (N 1)) *
          left.map (Polynomial.C : K →+* Polynomial K)) := by
  have h : (inv iRef).map (Polynomial.C : K →+* Polynomial K) *
      iRef.map (Polynomial.C : K →+* Polynomial K) = 1 := by
    rw [← Matrix.map_mul,inv_left _ iRef_nonzero,Matrix.map_one]
  unfold Agent105MarkedDefectClosure.normalizedPolynomial shortPolynomial
  calc
    _ = (clearedMatrix 3 *
        ((inv iRef).map (Polynomial.C : K →+* Polynomial K) *
          iRef.map (Polynomial.C : K →+* Polynomial K))) *
          ActualReceiverBlockCertificate.blockAdj (N 1) *
          left.map (Polynomial.C : K →+* Polynomial K) := by rw [h,mul_one]
    _ = _ := by noncomm_ring

/-- An explicitly supplied quotient matrix for the shorter numerator
gives an explicitly computed quotient matrix for the original one.
This permits reuse of polynomial-division output without recomputing
the degree-eight scalar divisions. The hypothesis is the actual
coefficient identity to certify, not an anchor check. -/
theorem lift_quotient (Q : PM)
    (h : shortPolynomial = cubic • Q) :
    Agent105MarkedDefectClosure.normalizedPolynomial =
      cubic • (Q *
        ((iRef.map (Polynomial.C : K →+* Polynomial K) *
          ActualReceiverBlockCertificate.blockAdj (N 1)) *
          left.map (Polynomial.C : K →+* Polynomial K))) := by
  rw [normalized_factor,h,Matrix.smul_mul]

/-- Constant-gauge quadratic alternative. Its coefficient ring
contains the selected root, so it must use the linear root factor,
NOT the full cubic. This distinction avoids an invalid inference
from a marked evaluation to all three cubic roots. -/
namespace Quadratic
open RelativeGraphSource (movingBase)
open RelativeReceivingRoot (actualInput)

def A (i : Fin 4) : M :=
  inv left * ReceiverAffine.A movingBase actualInput.u actualInput.a i * inv iRef

def B (i : Fin 4) : M :=
  inv left * ReceiverAffine.C movingBase actualInput.u actualInput.a i * inv iRef

theorem affine_eval (i : Fin 4) :
    A i + actualInput.b • B i = scalar i • slice i := by
  have hv := N_value i
  change (ReceiverAffine.P movingBase actualInput.u actualInput.a i).map
    (Polynomial.evalRingHom actualInput.b) = scalar i • (left * value i) at hv
  rw [ReceiverAffine.eval_P] at hv
  calc
    _ = inv left *
      (ReceiverAffine.A movingBase actualInput.u actualInput.a i +
        actualInput.b • ReceiverAffine.C movingBase actualInput.u actualInput.a i) *
        inv iRef := by
      simp only [A,B,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
    _ = inv left * (scalar i • (left * value i)) * inv iRef := by rw [hv]
    _ = _ := by
      rw [Matrix.mul_smul,Matrix.smul_mul,← mul_assoc (inv left) left (value i),
        inv_left _ left_nonzero,one_mul]
      rfl

def c0 : M := A 2 * A 3 - A 3 * A 2
def c1 : M := A 2 * B 3 + B 2 * A 3 - (A 3 * B 2 + B 3 * A 2)
def c2 : M := B 2 * B 3 - B 3 * B 2

def polynomial (i j : Fin 8) : Polynomial K :=
  Polynomial.C (c0 i j) + Polynomial.C (c1 i j) * Polynomial.X +
    Polynomial.C (c2 i j) * Polynomial.X^2

/-- Explicit synthetic quotient at the marked root. This identity is
valid before any vanishing assertion. -/
def quotient (i j : Fin 8) : Polynomial K :=
  Polynomial.C (c1 i j) + Polynomial.C (c2 i j) *
    (Polynomial.X + Polynomial.C actualInput.b)

theorem quotient_remainder (i j : Fin 8) :
    polynomial i j =
      (Polynomial.X - Polynomial.C actualInput.b) * quotient i j +
        Polynomial.C (c0 i j + actualInput.b * c1 i j +
          actualInput.b^2 * c2 i j) := by
  simp only [polynomial,quotient,Polynomial.C_add,Polynomial.C_mul,Polynomial.C_pow]
  ring

/-- The scalar remainder matrix is exactly the original physical
commutator, up to the two certified nonzero odd scales. -/
theorem remainder_exact :
    c0 + actualInput.b • c1 + actualInput.b^2 • c2 =
      (scalar 2 * scalar 3) • defect 3 := by
  calc
    _ = (A 2 + actualInput.b • B 2) * (A 3 + actualInput.b • B 3) -
        (A 3 + actualInput.b • B 3) * (A 2 + actualInput.b • B 2) := by
      simp only [c0,c1,c2,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
        Matrix.mul_smul,smul_smul,smul_add,smul_sub,pow_two]
      abel
    _ = _ := by
      rw [affine_eval,affine_eval]
      simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
      rw [mul_comm (scalar 3) (scalar 2),← smul_sub]
      rfl

/-- Actual evaluation of the explicit remainder, not a specialization
of a generic polynomial at an unrelated sample. -/
theorem remainder_entry (i j : Fin 8) :
    c0 i j + actualInput.b * c1 i j + actualInput.b^2 * c2 i j =
      (scalar 2 * scalar 3) * defect 3 i j := by
  have h := congrFun (congrFun remainder_exact i) j
  simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] using h

end Quadratic

section Marked
open Agent33MarkedDescentFinal
open Agent72MarkedOdd (B C defect1)
open Agent95MarkedDefect1 (cross_commutes_ZB defect1_iff_original_commute)

theorem defect1_of_short_certificate (ha : Agent66Completion.SingleAxis)
    (h : ShortCertificate) : defect1 = 0 := by
  have hz := cross_commutes_ZB
    (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha))
  exact (defect1_iff_original_commute hz).mpr (commute_of_short_certificate h)

end Marked
end
end Brent.Paper2.Nonlinear.Agent138MarkedDivisibility
