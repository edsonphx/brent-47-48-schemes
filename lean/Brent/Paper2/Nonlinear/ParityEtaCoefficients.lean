import Brent.Paper2.Nonlinear.ParityBoundaryCoefficients
import Brent.Paper2.Nonlinear.EtaNumeratorPolynomials

/-! Exact source parity covariance for the original archived eta
correction. The three numerator certificates below are identities
in all six physical parameters. Their connection to the archive is
the unchanged `eta_binding` theorem; no special anchor is used. -/
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace Brent.Paper2.Nonlinear.Receiving.ParityEtaCoefficients
open PhysicalSource GraphReflection DonorDivisionBoundary EtaDivisionData
open DonorDivisionPolynomial DonorDivisionActualCoefficients ParityBoundaryCoefficients
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The diagonal numerator transforms with weight five. -/
theorem numerator_diagonal_transform (p : Base K) (hz : p.z+1 ≠ 0) :
    etaNumer (parityInvolution p) 0 0 = -etaNumer p 0 0 / (p.z+1)^5 := by
  simp only [etaNumer, Matrix.of_apply, Matrix.cons_val_zero, parityInvolution]
  field_simp [hz] <;> ring

/-- The lower numerator has a triangular transformation, with the
same boundary transition as the two scalar receiving directions. -/
theorem numerator_lower_certificate (p : Base K) (hz : p.z+1 ≠ 0) :
    p.A*xN p*(p.z+1)^7*etaNumer (parityInvolution p) 1 0 -
      pN0 p*etaNumer p 0 0 + p.A*ON p 1 0*etaNumer p 1 0 = 0 := by
  simp only [etaNumer, xN, BN, ON, pN0, W,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.head_fin_const, parityInvolution]
  field_simp [hz] <;> ring

/-- The only certificate requiring the archived scalar lists. Its
left side is the exact trace combination entering correction transport. -/
theorem trace_numerator_certificate (p : Base K) (hz : p.z+1 ≠ 0) :
    ON p 1 0*etaNumer p 0 1 + (ON p 0 0-ON p 1 1)*etaNumer p 0 0 +
      p.A*ON p 1 0*etaNumer p 1 0 +
      p.A*xN p*(p.z+1)^5*etaDen (parityInvolution p) = 0 := by
  simp [etaNumer, etaDen, denomDataP, denomDataTerms, value,
    f10P, f10Terms, f16P, f16Terms, f17P, f17Terms, f18P, f18Terms,
    xN, BN, ON, PhysicalSource.L, Fin.prod_univ_succ, parityInvolution]
  field_simp [hz] <;> ring

theorem numerator_lower_transform (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) :
    etaNumer (parityInvolution p) 1 0 =
      (pN0 p*etaNumer p 0 0-p.A*ON p 1 0*etaNumer p 1 0) /
        (p.A*xN p*(p.z+1)^7) := by
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero ha hx) (pow_ne_zero 7 hz))).mpr
  linear_combination numerator_lower_certificate p hz

/-- Physical value of the original compact eta numerator. -/
def etaValue (p : Base K) : M2 (K := K) := eScale p • etaNumer p

def parityTrace (p : Base K) : K :=
  etaValue p 0 1 + cg (parityInvolution p)*etaValue p 0 0 + p.A*etaValue p 1 0

theorem scale_transform (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hF : F p ≠ 0) (he : etaDen (parityInvolution p) ≠ 0) :
    eScale (parityInvolution p) =
      lvN p*(p.z+1) / (p.A*F p*etaDen (parityInvolution p)) := by
  rw [eScale, F_transform p hz, lvN_transform p hz, parityInvolution_z1 p hz]
  change (-lvN p/(p.z+1)^8) /
    (p.A*(p.z+1)⁻¹*(-F p/(p.z+1)^8)*etaDen (parityInvolution p)) = _
  field_simp [hz, ha, hF, he] <;> ring

/-- Closed formula for the correction transport denominator. -/
theorem parityTrace_formula (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hl : lvN p ≠ 0) (hy : ON p 1 0 ≠ 0)
    (he : etaDen p ≠ 0) :
    parityTrace p =
      -(xN p*F p*(p.z+1)^4*etaDen (parityInvolution p)) /
        (ON p 1 0*lvN p*etaDen p) := by
  have ht : ON p 1 0*etaNumer p 0 1 +
      (ON p 0 0-ON p 1 1)*etaNumer p 0 0 +
      p.A*ON p 1 0*etaNumer p 1 0 =
        -(p.A*xN p*(p.z+1)^5*etaDen (parityInvolution p)) := by
    linear_combination trace_numerator_certificate p hz
  calc
    parityTrace p = (eScale p/ON p 1 0) *
      (ON p 1 0*etaNumer p 0 1 + (ON p 0 0-ON p 1 1)*etaNumer p 0 0 +
        p.A*ON p 1 0*etaNumer p 1 0) := by
      rw [parityTrace, cg_transform p hz]
      simp only [etaValue, Matrix.smul_apply, smul_eq_mul]
      field_simp [hy] <;> ring
    _ = _ := by
      rw [ht]
      unfold eScale
      field_simp [hz, ha, hl, hy, he] <;> ring

/-- Every factor controlling the parity trace is an original
physical numerator or denominator. -/
theorem parityTrace_ne_zero (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) : parityTrace p ≠ 0 := by
  rw [parityTrace_formula p hz ha hl hy he]
  exact div_ne_zero
    (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hF)
      (pow_ne_zero 4 hz)) he')) (mul_ne_zero (mul_ne_zero hy hl) he)

/-- Applying the physical parity involution inverts the trace
coefficient, as required by the two receiving coordinate charts. -/
theorem parityTrace_involution (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) :
    parityTrace (parityInvolution p) = (parityTrace p)⁻¹ := by
  have hz' : (parityInvolution p).z+1 ≠ 0 := by
    rw [parityInvolution_z1 p hz]
    exact inv_ne_zero hz
  have hl' : lvN (parityInvolution p) ≠ 0 := by
    rw [lvN_transform p hz]
    exact div_ne_zero (neg_ne_zero.mpr hF) (pow_ne_zero 8 hz)
  have hy' : ON (parityInvolution p) 1 0 ≠ 0 := by
    rw [ON_transform p hz]
    change ((p.z+1)^3)⁻¹ * xN p ≠ 0
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero 3 hz)) hx
  rw [parityTrace_formula (parityInvolution p) hz' ha hl' hy' he',
    parityTrace_formula p hz ha hl hy he,
    xN_transform p hz, F_transform p hz, parityInvolution_z1 p hz,
    parityInvolution_twice p hz, ON_transform p hz, lvN_transform p hz]
  simp only [Matrix.smul_apply, smul_eq_mul]
  unfold xN at hx ⊢
  field_simp [hz, hx, hl, hF, hy, he, he'] <;> ring

/-- First coordinate of the exact eta-column transport law. -/
theorem column_first (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) :
    parityTrace p*etaValue (parityInvolution p) 0 0 +
      boundaryAValue (parityInvolution p) 0 0*etaValue p 0 0 = 0 := by
  rw [parityTrace_formula p hz ha hl hy he,
    boundaryA_diagonal_transform p hz ha hF hy]
  simp only [etaValue, Matrix.smul_apply, smul_eq_mul]
  rw [scale_transform p hz ha hF he', numerator_diagonal_transform p hz]
  unfold eScale
  field_simp [hz, ha, hl, hF, hy, he, he'] <;> ring

/-- Second coordinate of the same law. -/
theorem column_second (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) :
    parityTrace p*etaValue (parityInvolution p) 1 0 +
      boundaryAValue (parityInvolution p) 1 0*etaValue p 0 0 +
      lowerC (parityInvolution p)*etaValue p 1 0 = 0 := by
  rw [parityTrace_formula p hz ha hl hy he,
    boundaryA_lower_transform p hz ha hF hy, lowerC_transform p hz hF]
  simp only [etaValue, Matrix.smul_apply, smul_eq_mul]
  rw [scale_transform p hz ha hF he', numerator_lower_transform p hz ha hx]
  unfold eScale
  field_simp [hz, ha, hx, hl, hF, hy, he, he'] <;> ring

/-- All transformed eta coefficients are the original physical
ones, and the transition is the original boundary change of basis. -/
theorem column_transport (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hF : F p ≠ 0)
    (hy : ON p 1 0 ≠ 0) (he : etaDen p ≠ 0)
    (he' : etaDen (parityInvolution p) ≠ 0) (i : Fin 2) :
    parityTrace p*etaValue (parityInvolution p) i 0 +
      (transition (parityInvolution p)*etaValue p) i 0 = 0 := by
  fin_cases i
  · simpa [transition, Matrix.mul_apply, Fin.sum_univ_two] using
      column_first p hz ha hl hF hy he he'
  · simpa [transition, Matrix.mul_apply, Fin.sum_univ_two, add_assoc] using
      column_second p hz ha hx hl hF hy he he'

end Brent.Paper2.Nonlinear.Receiving.ParityEtaCoefficients
