import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.InverseFactorCancellation
import Brent.Paper2.Nonlinear.SparseAlternatingInverse

/-! Explicit sparse inversion of the original physical weighted source.

The source alternating numerator has six entries. Its Pfaffian is
`4*A*T*r*(s+r)*(s*r+1)`, and its remaining scalar is the original archived
eta denominator. Consequently the common receiving factor Q has an
explicit inverse on the original source open. No inverse of Q, weightedZ,
or the donor reference occurs in that formula, and no additional Q-unit
hypothesis is used. -/
namespace Brent.Paper2.Nonlinear.PhysicalWeightedInverse

open PhysicalSource SourceAlternating Receiving
open Receiving.SourceAffineBinding Receiving.DonorDivisionWords
open Receiving.DonorDivisionPolynomial Receiving.DonorDivisionActualCoefficients
open Receiving.ActualDonorDivision Receiving.CubicBalance Receiving.GraphReflection
open PhysicalReference (weightedZ)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def blockInverse (p : Base K) : M4 (K := K) :=
  SparseAlternatingInverse.inverse (zWeight p * zScale p)
    (DonorPolynomial.colScale p) (entries (tiny p))

theorem zWeight_nonzero (p : Base K) (u : UnitOpen p) (hc : cgDen p ≠ 0) :
    zWeight p ≠ 0 := by
  apply div_ne_zero
  · simp only [rdFactor]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        u.z1 u.wz) u.z2) u.w) (pow_ne_zero _ u.T)) u.A)
      (pow_ne_zero _ u.A1)) (pow_ne_zero _ u.k)) u.G
  · exact mul_ne_zero (mul_ne_zero (recDen_ne p u) (donDen_ne p u)) hc

theorem zScale_nonzero (p : Base K) (u : UnitOpen p) (hr : p.r ≠ 0)
    (he : EtaDivisionData.etaDen p ≠ 0) : zScale p ≠ 0 := by
  rw [zScale_binding p hr]
  apply mul_ne_zero _ he
  simp only [zUnit, srUnit]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero
      u.A (mul_ne_zero u.sr u.sr1)) u.z) u.z1) u.z2) u.w) u.wz) u.G

theorem tiny_pf_nonzero (p : Base K) (u : UnitOpen p) (hr : p.r ≠ 0) :
    pf (tiny p) ≠ 0 := by
  rw [tiny_pf_factor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (by norm_num) u.A) u.T) hr) (mul_ne_zero u.sr u.sr1)

/-- Exact cancellation of all auxiliary source factors in the inverse
denominator. The archived eta polynomial retains its original scale. -/
theorem inverse_denominator (p : Base K) (u : UnitOpen p)
    (hr : p.r ≠ 0) (hc : cgDen p ≠ 0) :
    (zWeight p * zScale p) * pf (tiny p) =
      p.r * EtaDivisionData.etaDen p /
        (16 * p.A * (p.A + 1) * k p * cgDen p) := by
  rw [zScale_binding p hr, tiny_pf_factor]
  unfold zWeight recDen donDen SourceEvenDet.recvDen
    DonorPolynomial.denominator sourceDen DonorPolynomial.graphDen
    rdFactor zUnit srUnit
  field_simp [u.A, u.T, u.A1, u.k, u.sr, u.sr1, u.z,
    u.z1, u.z2, u.w, u.wz, u.G, hc]
  ring

/-- Only the six-entry Pfaffian numerator and scalar source denominators
remain. No determinant or matrix inverse is present on the right. -/
theorem blockInverse_compact (p : Base K) (u : UnitOpen p)
    (hr : p.r ≠ 0) (hc : cgDen p ≠ 0) :
    blockInverse p =
      (16 * p.A * (p.A + 1) * k p * cgDen p /
        (p.r * EtaDivisionData.etaDen p)) •
      (SparseAlternatingInverse.diagonalInverse (DonorPolynomial.colScale p) *
        tinyAdj p *
        SparseAlternatingInverse.diagonalInverse (DonorPolynomial.colScale p)) := by
  unfold blockInverse SparseAlternatingInverse.inverse
  change ((zWeight p * zScale p) * pf (tiny p))⁻¹ • _ = _
  rw [inverse_denominator p u hr hc, inv_div]
  rfl

/-- All denominators are original physical source exclusions or etaDen. -/
theorem blockInverse_left (p : Base K) (u : UnitOpen p)
    (hr : p.r ≠ 0) (hc : cgDen p ≠ 0) (he : EtaDivisionData.etaDen p ≠ 0) :
    blockInverse p * rawZ p = 1 := by
  have h := SparseAlternatingInverse.inverse_left (zWeight p * zScale p)
    (DonorPolynomial.colScale p) (entries (tiny p))
    (mul_ne_zero (zWeight_nonzero p u hc) (zScale_nonzero p u hr he))
    (DonorPolynomial.colScale_ne p u) (tiny_pf_nonzero p u hr)
  rw [tiny_entries] at h
  rw [raw_z_binding p u hc, z_factor p hr]
  simpa only [blockInverse, col, Matrix.mul_smul, Matrix.smul_mul, smul_smul] using h

theorem blockInverse_right (p : Base K) (u : UnitOpen p)
    (hr : p.r ≠ 0) (hc : cgDen p ≠ 0) (he : EtaDivisionData.etaDen p ≠ 0) :
    rawZ p * blockInverse p = 1 :=
  Matrix.mul_eq_one_comm.mp (blockInverse_left p u hr hc he)

def weightedInverse (b : GraphBase K) : M8 (K := K) :=
  graded b.physical 0 (fun p _ => blockInverse p)

theorem weightedInverse_even (b : GraphBase K) : even (weightedInverse b) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have h : (i.val / 4 + j.val / 4) % 2 ≠ 0 := by omega
  simp [weightedInverse, graded, h]

theorem weightedInverse_blocks (b : GraphBase K) :
    block (weightedInverse b) 0 = blockInverse b.physical ∧
      block (weightedInverse b) 1 = blockInverse (flip b.physical) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

/-- The full inverse retains the physical lower parity block. -/
theorem weightedInverse_left (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    weightedInverse b * weightedZ b = 1 := by
  have hc : cgDen b.physical ≠ 0 := by
    rw [← neg_neg (cgDen b.physical), ← xN_cgDen]
    exact neg_ne_zero.mpr (DonorDivisionBoundary.xN_ne b u)
  apply even_eq_of_blocks _ _
    (even_mul (weightedInverse_even b) (Z_even b u.physical hd)) even_one
  intro g
  rw [block_mul _ _ (weightedInverse_even b), block_one,
    weightedZ_block_raw b u hd hc]
  fin_cases g
  · rw [(weightedInverse_blocks b).1]
    exact blockInverse_left b.physical u.physical hr hc he
  · rw [(weightedInverse_blocks b).2]
    exact blockInverse_left (flip b.physical) u.physical.flip
      (neg_ne_zero.mpr hr) hc (by
        rw [etaDen_flip]
        exact neg_ne_zero.mpr he)

theorem weightedInverse_right (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    weightedZ b * weightedInverse b = 1 :=
  Matrix.mul_eq_one_comm.mp (weightedInverse_left b u hd hr he)

/-- The original weighted source also certifies the reference pairing
row, eliminating the independent reference-row unit obligation. -/
theorem Lrow_nonzero (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) : (Lrow b 1).det ≠ 0 := by
  have hi : Lrow b 1 * (Q b * D b.physical 1 * weightedInverse b) = 1 := by
    calc
      _ = weightedZ b * weightedInverse b := by
        simp only [Lrow, weightedZ, cache_eq, mul_assoc]
      _ = 1 := weightedInverse_right b u hd hr he
  have h := congrArg Matrix.det hi
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

def qInverse (b : GraphBase K) : M8 (K := K) :=
  D b.physical 1 * weightedInverse b * Lrow b 1

def xInverse (b : GraphBase K) : M8 (K := K) :=
  D b.physical 1 * weightedInverse b * Lrow b 0

theorem qInverse_left (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    qInverse b * Q b = 1 := by
  apply InverseFactorCancellation.inverse_factor_left
    (D b.physical 1) (weightedInverse b) (Lrow b 1) (Q b)
    (weightedZ b) (inv (D b.physical 1))
  · simp only [weightedZ, cache_eq, Lrow]
  · exact weightedInverse_left b u hd hr he
  · exact inv_right _ hd

theorem qInverse_right (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    Q b * qInverse b = 1 :=
  Matrix.mul_eq_one_comm.mp (qInverse_left b u hd hr he)

/-- The independent Q-unit obligation follows from the source factors. -/
theorem Q_nonzero (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) : (Q b).det ≠ 0 := by
  have h := congrArg Matrix.det (qInverse_left b u hd hr he)
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, mul_zero] at h
  exact zero_ne_one h

theorem qInverse_eq (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    qInverse b = inv (Q b) :=
  (inv_of_left _ _ (qInverse_left b u hd hr he)).symm

/-- The second physical reference row removes the donor inverse from Q⁻¹X. -/
theorem xInverse_eq (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    xInverse b = inv (Q b) * X b := by
  have hL : Lrow b 0 = Lrow b 1 * X b := by
    simpa only [Lrow, PhysicalReference.refR, cache_eq, zero_smul,
      add_zero, shift] using PhysicalReference.reference_linear b u.physical hd 0
  rw [xInverse, hL, ← mul_assoc, ← qInverse_eq b u hd hr he]
  rfl

end Brent.Paper2.Nonlinear.PhysicalWeightedInverse
