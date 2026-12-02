import Brent.Paper2.Nonlinear.PhysicalParityInvolution
import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Mathlib.Tactic.LinearCombination

/-! Exact covariance of the physical boundary coefficients under the
source parity involution.  The calculation keeps the two original
two-by-two graph matrices and their trace and determinant unexpanded.
This produces short certificates for the transformed scalar weights
used in the receiving correction. -/
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Brent.Paper2.Nonlinear.Receiving.ParityBoundaryCoefficients

open PhysicalSource GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem BN_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    BN (parityInvolution p) = ((p.z + 1)^3)⁻¹ • ON p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [BN, ON, Matrix.smul_apply, smul_eq_mul]
  all_goals
    try rw [parityInvolution_L p hz]
    dsimp only [parityInvolution]
    field_simp [hz] <;> ring

theorem ON_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    ON (parityInvolution p) = ((p.z + 1)^3)⁻¹ • BN p := by
  have h := BN_transform (parityInvolution p)
    (by rw [parityInvolution_z1 p hz]; exact inv_ne_zero hz)
  rw [parityInvolution_twice p hz, parityInvolution_z1 p hz] at h
  have he := congrArg (fun M : M2 (K := K) => ((p.z + 1)^3)⁻¹ • M) h
  simpa [smul_smul, hz] using he.symm

theorem ON_trace (p : Base K) : tr (ON p) = hn p := by
  simp [hn, tr, BN, ON]
  ring

theorem ON_det (p : Base K) : det (ON p) = dn p * (p.z + 1)^2 := by
  simp [dn, det, BN, ON, PhysicalSource.L]
  ring

theorem hn_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    hn (parityInvolution p) = hn p / (p.z + 1)^3 := by
  change tr (BN (parityInvolution p)) = hn p / (p.z+1)^3
  rw [BN_transform p hz]
  simp only [tr, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_add]
  change ((p.z + 1)^3)⁻¹ * tr (ON p) = _
  rw [ON_trace]
  ring

theorem dn_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    dn (parityInvolution p) = dn p / (p.z + 1)^4 := by
  change det (BN (parityInvolution p)) = dn p / (p.z+1)^4
  rw [BN_transform p hz]
  have he : det (((p.z + 1)^3)⁻¹ • ON p) =
      (((p.z + 1)^3)⁻¹)^2 * det (ON p) := by
    simp only [det, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [he, ON_det]
  field_simp [hz] <;> ring

/-- A short expression for the original odd frame denominator. -/
theorem lvN_reduced (p : Base K) :
    lvN p = -(4*dn p*(p.z+1)^2 + (hn p)^2*p.z*(p.z+2)) := by
  unfold lvN F
  ring

theorem F_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    F (parityInvolution p) = -lvN p / (p.z + 1)^8 := by
  rw [F, hn_transform p hz, dn_transform p hz, lvN_reduced]
  simp only [parityInvolution]
  field_simp [hz] <;> ring

theorem lvN_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    lvN (parityInvolution p) = -F p / (p.z + 1)^8 := by
  rw [lvN_reduced, hn_transform p hz, dn_transform p hz]
  simp only [F, parityInvolution]
  field_simp [hz] <;> ring

theorem pN0_diagonals (p : Base K) :
    pN0 p = BN p 0 0 * (p.z + 1)^2 - ON p 0 0 := by
  simp [pN0, BN, ON, PhysicalSource.L, W]
  ring

theorem pN1_diagonals (p : Base K) :
    pN1 p = BN p 0 0 * (p.z + 1)^2 - ON p 1 1 := by
  rw [pN1, pN0_diagonals]
  ring

theorem pN0_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    pN0 (parityInvolution p) = -pN0 p / (p.z + 1)^5 := by
  unfold pN0
  rw [parityInvolution_W p hz]
  dsimp only [parityInvolution]
  field_simp [hz] <;> ring

theorem ellN_reduced (p : Base K) :
    ellN p = p.z *
      (((hn p)^2*(p.z+2)^2 - 4*dn p*(p.z+1)^2)*BN p 0 0 -
        4*dn p*hn p*(p.z+1)) := by
  have ht : BN p 1 1 = hn p - BN p 0 0 := by
    unfold hn tr
    ring
  simp only [ellN, alphaN, betaN, aN, bN, F]
  rw [ht]
  ring

/-- Exact numerator certificate for the transformed first scalar
boundary weight.  This is a polynomial identity at the original
physical source, independent of the receiving parameters. -/
theorem ellN_transform_certificate (p : Base K) (hz : p.z + 1 ≠ 0) :
    ellN (parityInvolution p)*(p.z+1)^12 +
      (F p*(p.z+1)+lvN p)*pN0 p + ellN p*(p.z+1)^2 = 0 := by
  rw [ellN_reduced, hn_transform p hz, dn_transform p hz]
  have hb := congrFun (congrFun (BN_transform p hz) 0) 0
  change BN (parityInvolution p) 0 0 =
    ((p.z+1)^3)⁻¹ * ON p 0 0 at hb
  rw [hb, ellN_reduced, pN0_diagonals, lvN_reduced]
  simp only [F, parityInvolution]
  field_simp [hz] <;> ring

theorem ellN_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    ellN (parityInvolution p) =
      -((F p*(p.z+1)+lvN p)*pN0 p + ellN p*(p.z+1)^2) / (p.z+1)^12 := by
  apply (eq_div_iff (pow_ne_zero 12 hz)).mpr
  linear_combination ellN_transform_certificate p hz

theorem xN_transform (p : Base K) (hz : p.z + 1 ≠ 0) :
    xN (parityInvolution p) = ON p 1 0 / (p.z+1)^3 := by
  have h := congrFun (congrFun (BN_transform p hz) 1) 0
  simpa [xN, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using h

theorem cg_diagonal_ratio (p : Base K) :
    cg p = (BN p 0 0 - BN p 1 1) / xN p := by
  have hn :
      (p.A-p.T)^2*(p.w+p.z)^2*(p.z+2) -
        p.A*(p.T+1)^2*p.w^2*(p.z+2) - 4*p.A*p.T*p.z =
          -(BN p 0 0 - BN p 1 1) := by
    simp [BN, PhysicalSource.L]
    ring
  have hd :
      p.w*(p.A-p.T)*(p.T+1)*(p.w+p.z)*(p.z+2) = -xN p := by
    simp [xN, BN]
    ring
  rw [cg, hn, hd]
  exact neg_div_neg_eq _ _

theorem cg_transform (p : Base K) (hz : p.z+1 ≠ 0) :
    cg (parityInvolution p) = (ON p 0 0 - ON p 1 1) / ON p 1 0 := by
  rw [cg_diagonal_ratio, xN_transform p hz]
  have h0 := congrFun (congrFun (BN_transform p hz) 0) 0
  have h1 := congrFun (congrFun (BN_transform p hz) 1) 1
  change BN (parityInvolution p) 0 0 = ((p.z+1)^3)⁻¹*ON p 0 0 at h0
  change BN (parityInvolution p) 1 1 = ((p.z+1)^3)⁻¹*ON p 1 1 at h1
  rw [h0, h1]
  by_cases hy : ON p 1 0 = 0
  · simp [hy]
  · field_simp [hz, hy] <;> ring

/-- Compact forms of the original scalar boundary coefficients.
Their physical binding is the existing `boundary_a` and `boundary_b`
formula together with `gauge_lv`. -/
def scalarA (p : Base K) : K := ellN p / (xN p * lvN p)
def scalarC (p : Base K) : K := -p.A * (F p*(p.z+1)+lvN p) / lvN p
def lowerC (p : Base K) : K := -(F p*(p.z+1)) / lvN p

theorem scalarA_transform (p : Base K) (hz : p.z+1 ≠ 0)
    (hF : F p ≠ 0) (hy : ON p 1 0 ≠ 0) :
    scalarA (parityInvolution p) =
      ((F p*(p.z+1)+lvN p)*pN0 p + ellN p*(p.z+1)^2) /
        (ON p 1 0*F p*(p.z+1)) := by
  rw [scalarA, ellN_transform p hz, xN_transform p hz, lvN_transform p hz]
  field_simp [hz, hF, hy] <;> ring

theorem scalarC_transform (p : Base K) (hz : p.z+1 ≠ 0) (hF : F p ≠ 0) :
    scalarC (parityInvolution p) =
      -p.A * (F p*(p.z+1)+lvN p) / (F p*(p.z+1)) := by
  rw [scalarC, F_transform p hz, lvN_transform p hz, parityInvolution_z1 p hz]
  simp only [parityInvolution]
  field_simp [hz, hF] <;> ring

theorem lowerC_transform (p : Base K) (hz : p.z+1 ≠ 0) (hF : F p ≠ 0) :
    lowerC (parityInvolution p) = -lvN p / (F p*(p.z+1)) := by
  rw [lowerC, F_transform p hz, lvN_transform p hz, parityInvolution_z1 p hz]
  field_simp [hz, hF] <;> ring

theorem boundaryA_diagonal (p : Base K) (ha : p.A ≠ 0)
    (hx : xN p ≠ 0) (hl : lvN p ≠ 0) (hz : p.z+1 ≠ 0) :
    boundaryAValue p 0 0 = -(F p*ON p 1 0) / (xN p*lvN p*(p.z+1)) := by
  simp only [boundaryAValue, oddAN, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero]
  field_simp [ha, hx, hl, hz] <;> ring

theorem boundaryA_lower (p : Base K) :
    boundaryAValue p 1 0 = -(F p*pN0 p) / (p.A*xN p*lvN p*(p.z+1)) := by
  simp [boundaryAValue, oddAN, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The transformed graph coefficient is the exact trace relation
of the original odd boundary matrix. -/
theorem boundary_trace_identity (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0)
    (hy : ON p 1 0 ≠ 0) :
    boundaryAValue p 0 1 + cg (parityInvolution p)*boundaryAValue p 0 0 +
      p.A*boundaryAValue p 1 0 = 0 := by
  rw [cg_transform p hz]
  simp only [boundaryAValue, oddAN, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  field_simp [ha, hx, hl, hz, hy]
  unfold pN1
  ring

/-- First coordinate of the original scalar row under source
involution.  All coefficients are the physical polynomial formulas. -/
theorem scalar_row_first (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0)
    (hF : F p ≠ 0) (hy : ON p 1 0 ≠ 0) :
    scalarA (parityInvolution p)*boundaryAValue p 0 0 +
      scalarC (parityInvolution p)*boundaryAValue p 1 0 + scalarA p = 0 := by
  rw [scalarA_transform p hz hF hy, scalarC_transform p hz hF,
    boundaryA_diagonal p ha hx hl hz, boundaryA_lower]
  unfold scalarA
  field_simp [ha, hx, hl, hz, hF, hy] <;> ring

/-- Second coordinate of the same row identity. -/
theorem scalar_row_second (p : Base K) (hz : p.z+1 ≠ 0)
    (hl : lvN p ≠ 0) (hF : F p ≠ 0) :
    scalarC (parityInvolution p)*lowerC p + scalarC p = 0 := by
  rw [scalarC_transform p hz hF]
  unfold lowerC scalarC
  field_simp [hl, hz, hF] <;> ring

/-- The two affine physical boundary directions form a triangular
change of basis between the even and odd source charts. -/
def transition (p : Base K) : M2 (K := K) :=
  !![boundaryAValue p 0 0, 0; boundaryAValue p 1 0, lowerC p]

theorem boundaryA_diagonal_transform (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hF : F p ≠ 0) (hy : ON p 1 0 ≠ 0) :
    boundaryAValue (parityInvolution p) 0 0 =
      -(xN p*lvN p*(p.z+1)) / (ON p 1 0*F p) := by
  have hx' : xN (parityInvolution p) ≠ 0 := by
    rw [xN_transform p hz]
    exact div_ne_zero hy (pow_ne_zero 3 hz)
  have hl' : lvN (parityInvolution p) ≠ 0 := by
    rw [lvN_transform p hz]
    exact div_ne_zero (neg_ne_zero.mpr hF) (pow_ne_zero 8 hz)
  have hz' : (parityInvolution p).z+1 ≠ 0 := by
    rw [parityInvolution_z1 p hz]
    exact inv_ne_zero hz
  rw [boundaryA_diagonal (parityInvolution p) ha hx' hl' hz',
    F_transform p hz, ON_transform p hz, xN_transform p hz,
    lvN_transform p hz, parityInvolution_z1 p hz]
  simp only [Matrix.smul_apply, smul_eq_mul]
  change _ = -(BN p 1 0*lvN p*(p.z+1))/(ON p 1 0*F p)
  field_simp [hz, hF, hy] <;> ring

theorem boundaryA_lower_transform (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hF : F p ≠ 0) (hy : ON p 1 0 ≠ 0) :
    boundaryAValue (parityInvolution p) 1 0 =
      (pN0 p*lvN p) / (p.A*ON p 1 0*F p*(p.z+1)) := by
  rw [boundaryA_lower, F_transform p hz, pN0_transform p hz,
    xN_transform p hz, lvN_transform p hz, parityInvolution_z1 p hz]
  simp only [parityInvolution]
  field_simp [hz, ha, hF, hy] <;> ring

/-- The source change of boundary coordinates is exactly involutive. -/
theorem transition_involution (p : Base K) (hz : p.z+1 ≠ 0)
    (ha : p.A ≠ 0) (hx : xN p ≠ 0) (hl : lvN p ≠ 0)
    (hF : F p ≠ 0) (hy : ON p 1 0 ≠ 0) :
    transition (parityInvolution p) * transition p = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [transition, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const]
  all_goals
    simp only [boundaryA_diagonal_transform p hz ha hF hy,
      boundaryA_lower_transform p hz ha hF hy,
      lowerC_transform p hz hF,
      boundaryA_diagonal p ha hx hl hz, boundaryA_lower]
    simp only [lowerC]
    norm_num <;>
    field_simp [hz, ha, hx, hl, hF, hy] <;> ring

end Brent.Paper2.Nonlinear.Receiving.ParityBoundaryCoefficients
