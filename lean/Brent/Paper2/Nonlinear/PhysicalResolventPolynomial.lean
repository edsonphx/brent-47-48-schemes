import Brent.Paper2.Nonlinear.PhysicalWeightedInverse
import Brent.Paper2.Nonlinear.FirstJetResolvent

/-! Polynomial source words for the entire receiving resolvent.

The two original words JRed and Wdirection give Q⁻¹(1-tX) after
conjugation by the donor row gauge. This cancels the last donor reference
from the existing fullStar certificate. The resulting expression contains
only polynomial matrix products and scalar physical denominators. -/
namespace Brent.Paper2.Nonlinear.PhysicalResolventPolynomial

open PhysicalSource Receiving SourceAlternating
open Receiving.CubicBalance Receiving.GraphReflection
open Receiving.SourceAffineBinding Receiving.DonorDivisionWords
open Receiving.DonorDivisionPolynomial Receiving.DonorDivisionActualCoefficients
open Receiving.ActualDonorDivision Receiving.FirstJetResolvent

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def blockResolvent (p : Base K) (t : K) : M4 (K := K) :=
  (cgDen p / (scale p * EtaDivisionData.etaDen p)) •
    (don p * (JRed p * Wdirection p t) *
      SparseAlternatingInverse.diagonalInverse (DonorPolynomial.rowScale p))

theorem blockResolvent_mul_donor (p : Base K) (u : UnitOpen p)
    (t : K) (h : Fin 4) :
    blockResolvent p t * donor p h =
      (EtaDivisionData.etaDen p)⁻¹ • Wstar p t h := by
  let J := SparseAlternatingInverse.diagonalInverse (DonorPolynomial.rowScale p)
  have hJ : J * don p = 1 :=
    SparseAlternatingInverse.diagonal_left _ (DonorPolynomial.rowScale_ne p u)
  have hm : (don p * (JRed p * Wdirection p t) * J) *
      (don p * DonorPolynomial.P p h * col p) =
      don p * Wnumer p t h * col p := by
    calc
      _ = don p * (JRed p * Wdirection p t) * (J * don p) *
          DonorPolynomial.P p h * col p := by simp only [mul_assoc]
      _ = _ := by
        rw [hJ, mul_one]
        simp only [Wnumer, mul_assoc]
  rw [blockResolvent, SourceEvenDet.donor_factor p u h]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change _ • ((don p * (JRed p * Wdirection p t) * J) *
    (don p * DonorPolynomial.P p h * col p)) = _
  rw [hm, Wstar, smul_smul]
  congr 1
  simp only [donDen, div_eq_mul_inv, mul_inv_rev]
  ring

/-- Every scalar denominator is visible; the large source polynomial is
exactly the archived eta denominator with its original content. -/
theorem blockResolvent_scale (p : Base K) (u : UnitOpen p)
    (hr : p.r ≠ 0) (he : EtaDivisionData.etaDen p ≠ 0) :
    cgDen p / (scale p * EtaDivisionData.etaDen p) =
      (p.A - p.T) * (p.T + 1) /
        (4 * p.A^2 * p.T * p.r * p.z * G p * EtaDivisionData.etaDen p) := by
  unfold cgDen scale
  field_simp [u.A, u.T, hr, u.z, u.z2, u.w, u.wz, u.G, he]
  ring

def fullResolvent (b : GraphBase K) (t : K) : M8 (K := K) :=
  graded b.physical 0 (fun p _ => blockResolvent p t)

theorem fullResolvent_even (b : GraphBase K) (t : K) :
    even (fullResolvent b t) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have h : (i.val / 4 + j.val / 4) % 2 ≠ 0 := by omega
  simp [fullResolvent, graded, h]

theorem fullResolvent_blocks (b : GraphBase K) (t : K) :
    block (fullResolvent b t) 0 = blockResolvent b.physical t ∧
      block (fullResolvent b t) 1 = blockResolvent (flip b.physical) t := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

theorem fullResolvent_mul_reference (b : GraphBase K) (u : GraphOpen b) (t : K) :
    fullResolvent b t * D b.physical 1 =
      (EtaDivisionData.etaDen b.physical)⁻¹ • fullStar b t 1 := by
  apply full_eq_of_blocks
  intro g k
  rw [blockAt_even_mul _ _ (fullResolvent_even b t)]
  change block (fullResolvent b t) g * blockAt (D b.physical 1) g k =
    (EtaDivisionData.etaDen b.physical)⁻¹ • blockAt (fullStar b t 1) g k
  rw [donor_blockAt, fullStar_block]
  fin_cases g <;> fin_cases k
  · simpa only [if_pos rfl, (fullResolvent_blocks b t).1]
      using blockResolvent_mul_donor b.physical u.physical t 1
  · simp
  · simp
  · simp only [show (1 + 1) % 2 = 0 by decide, if_pos rfl,
      show (1 : Fin 2) ≠ 0 by decide, if_false, (fullResolvent_blocks b t).2]
    rw [blockResolvent_mul_donor (flip b.physical) u.physical.flip t 1,
      etaDen_flip, inv_neg, neg_smul, smul_neg]

/-- Cancel the certified donor reference. Both former Q and reference-row
unit hypotheses follow from the explicit physical weighted inverse. -/
theorem fullResolvent_eq (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) (t : K) :
    fullResolvent b t = inv (Q b) * ((1 : M8 (K := K)) - t • X b) := by
  have h := fullResolvent_mul_reference b u t
  rw [fullStar_binding b u hd hr
    (PhysicalWeightedInverse.Lrow_nonzero b u hd hr he)
    (PhysicalWeightedInverse.Q_nonzero b u hd hr he),
    smul_smul, inv_mul_cancel₀ he, one_smul] at h
  have hc := congrArg (fun M : M8 (K := K) => M * inv (D b.physical 1)) h
  simpa only [mul_assoc, inv_right _ hd, mul_one] using hc

theorem fullResolvent_zero (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    fullResolvent b 0 = inv (Q b) := by
  rw [fullResolvent_eq b u hd hr he]
  simp

end Brent.Paper2.Nonlinear.PhysicalResolventPolynomial
