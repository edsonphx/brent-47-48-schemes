import Brent.Paper2.Nonlinear.ActualAffineReceivingNormalization

/-! Exact cancellation of the inverse donor factors in the two actual
odd receiving pencils.  The remaining correction is the original
archived donor mixing matrix, with all physical unit conditions supplied
by the regular marked source.  Its normalized coefficients commute in
the actual donor algebra before the receiving cubic is imposed.
-/
namespace Brent.Paper2.Nonlinear.ActualOddDonorCorrection

open Residual Receiving
open RelativeSourceSubstitution (K)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
open RelativeReceivingRoot (actualSource actualInput)
open ActualReceiverRemainder (M)
open ActualAffineReceivingNormalization
open Receiving.ActualDonorDivision (fullMix)
open Receiving.DonorDivisionActualCoefficients (boundaryMatrix etaMatrix)
noncomputable section

local notation "g" => movingBase
local notation "v" => actualInput
local notation "p₀" => Receiving.ActualOddElimination.p g 0
local notation "p₁" => Receiving.ActualOddElimination.p g 1
local notation "Bsrc" => Receiving.ActualOddElimination.B g
local notation "Esrc" => Receiving.ActualOddElimination.E g
local notation "Dref" => PhysicalSource.D g.physical 1

/-- The inverse factors cancel against the exact physical donor quotient.
No condition on the receiving commutator or on a cubic remainder is used. -/
theorem inverse_correction (h : Fin 2) :
    xInv * Bsrc 0 h + qInv * Bsrc 2 h = Esrc h := by
  have hd : Receiving.Q g * Esrc h =
      Receiving.X g * Bsrc 0 h + Bsrc 2 h :=
    Receiving.ActualDonorDivision.actual_division g
      (ActualReflectedTarget.graphOpen g moving_marked)
      RelativeActualPair.donor_det_nonzero
      Residual.ActualOddElimination.Lrow_nonzero
      (ne_of_regular RelativeMovingRegular.r_regular (by decide))
      Residual.ActualOddElimination.etaDen_nonzero h
  calc
    _ = qInv * (Receiving.X g * Bsrc 0 h + Bsrc 2 h) := by
      rw [Matrix.mul_add, ← mul_assoc]
      rfl
    _ = qInv * (Receiving.Q g * Esrc h) := by rw [← hd]
    _ = Esrc h := by rw [← mul_assoc, qInv_left, one_mul]

/-- The original two by two correction, at an arbitrary affine coordinate.
In particular neither ruling coefficient nor the direction is inverted. -/
def mixing (x : K) : Matrix (Fin 2) (Fin 2) K :=
  v.a • boundaryMatrix g 0 + x • boundaryMatrix g 2 +
    (v.u * (x*p₀-v.a*p₁)) • etaMatrix g

def donorCorrection (x : K) (h : Fin 2) : M :=
  fullMix g (mixing x) h

theorem donor_correction_expansion (x : K) (h : Fin 2) :
    donorCorrection x h =
      v.a • Bsrc 0 h + x • Bsrc 2 h +
        (v.u * (x*p₀-v.a*p₁)) • Esrc h := by
  simp only [donorCorrection, mixing,
    Receiving.ActualOddElimination.fullMix_add,
    Receiving.ActualOddElimination.fullMix_smul]
  rfl

/-- The sparse normalization now contains no inverse acting on an odd
donor correction.  This equality holds for every affine coordinate. -/
theorem odd_normal_exact (x : K) (h : Fin 2) :
    oddNormal x h =
      oddWeight x •
        (PhysicalSource.R g.physical (ActualNumerators.oddIndex h) +
          v.u • (correction *
            PhysicalSource.R g.physical (ActualNumerators.oddIndex h))) +
      donorCorrection x h := by
  rw [oddNormal, inverse_correction, donor_correction_expansion]
  abel

def sourcePart (h : Fin 2) : M :=
  PhysicalSource.R g.physical (ActualNumerators.oddIndex h) +
    v.u • (correction * PhysicalSource.R g.physical (ActualNumerators.oddIndex h))

private theorem affine_coefficients (x : K) (h : Fin 2) :
    qInv * (ReceiverAffine.odd0 g v.u v.a h +
      x • ReceiverAffine.odd1 g v.u v.a h) =
    oddWeight x • sourcePart h + donorCorrection x h := by
  have he :
      ReceiverAffine.A g v.u v.a (ActualNumerators.oddIndex h) +
        x • ReceiverAffine.C g v.u v.a (ActualNumerators.oddIndex h) =
      ReceiverAffine.odd0 g v.u v.a h +
        x • ReceiverAffine.odd1 g v.u v.a h := by
    fin_cases h <;> rfl
  rw [← he, ← affine_at, odd_at, odd_normal_exact]
  rfl

/-- The constant affine coefficient has only the archived donor correction;
the two occurrences of the inverse-weighted boundary term cancel exactly. -/
theorem odd_constant_coefficient (h : Fin 2) :
    qInv * ReceiverAffine.odd0 g v.u v.a h =
      ReceiverAffine.q0 g v.a • sourcePart h +
        v.a • Bsrc 0 h - (v.u*v.a*p₁) • Esrc h := by
  have he := affine_coefficients 0 h
  simp only [zero_smul, add_zero, oddWeight, zero_mul,
    donor_correction_expansion, zero_sub] at he
  rw [he]
  module

/-- The linear affine coefficient has the same inverse cancellation.
These are coefficient identities over the actual characteristic-zero
field, not interpolation from residue values. -/
theorem odd_linear_coefficient (h : Fin 2) :
    qInv * ReceiverAffine.odd1 g v.u v.a h =
      ReceiverAffine.q1 g • sourcePart h + Bsrc 2 h +
        (v.u*p₀) • Esrc h := by
  have he := affine_coefficients 1 h
  simp only [one_smul, oddWeight, one_mul, donor_correction_expansion] at he
  calc
    _ = qInv * (ReceiverAffine.odd0 g v.u v.a h +
          ReceiverAffine.odd1 g v.u v.a h) -
        qInv * ReceiverAffine.odd0 g v.u v.a h := by
      rw [Matrix.mul_add]
      abel
    _ = _ := by
      rw [he, odd_constant_coefficient]
      module

/-- At the unchanged selected root this is exactly the archived mixing
matrix used in the original physical receiving definition. -/
theorem mixing_actual :
    mixing v.b = Receiving.ActualOddElimination.oddMixMatrix actualSource v := by
  rw [Receiving.ActualOddElimination.oddMix_boundary]
  rfl

def donorNormalized (x : K) (h : Fin 2) : M :=
  donorCorrection x h * inv Dref

theorem donor_normalized_expansion (x : K) (h : Fin 2) :
    donorNormalized x h =
      mixing x h 0 • ActualDonorWordSpan.donorNorm g 2 +
      mixing x h 1 • ActualDonorWordSpan.donorNorm g 3 := by
  simp only [donorNormalized, donorCorrection, fullMix,
    ActualDonorWordSpan.donorNorm, Matrix.add_mul, Matrix.smul_mul]

private theorem donor_mixes_commute (a b c d : K) :
    Commute
      (a • ActualDonorWordSpan.donorNorm g 2 +
        b • ActualDonorWordSpan.donorNorm g 3)
      (c • ActualDonorWordSpan.donorNorm g 2 +
        d • ActualDonorWordSpan.donorNorm g 3) := by
  have hd (i j : Fin 4) :
      Commute (ActualDonorWordSpan.donorNorm g i)
        (ActualDonorWordSpan.donorNorm g j) :=
    ActualDonorWordSpan.donorNorm_commute g moving_marked i j
  have hleft (j : Fin 4) :
      Commute (a • ActualDonorWordSpan.donorNorm g 2 +
        b • ActualDonorWordSpan.donorNorm g 3)
        (ActualDonorWordSpan.donorNorm g j) :=
    ((DonorCompatibility.commute_smul _ _ a (hd j 2)).add_right
      (DonorCompatibility.commute_smul _ _ b (hd j 3))).symm
  exact (DonorCompatibility.commute_smul _ _ c (hleft 2)).add_right
    (DonorCompatibility.commute_smul _ _ d (hleft 3))

/-- Every pair of correction matrices commutes after the original donor
normalization, even at independent affine coordinates.  This is an
identity in donor normalization; it does not replace the distinct
receiving-reference commutator required for compatibility. -/
theorem donor_normalized_commute (x y : K) (h k : Fin 2) :
    Commute (donorNormalized x h) (donorNormalized y k) := by
  rw [donor_normalized_expansion, donor_normalized_expansion]
  exact donor_mixes_commute _ _ _ _

theorem donor_commutator_zero (x y : K) (h k : Fin 2) :
    donorNormalized x h * donorNormalized y k -
      donorNormalized y k * donorNormalized x h = 0 :=
  sub_eq_zero.mpr (donor_normalized_commute x y h k).eq

end
end Brent.Paper2.Nonlinear.ActualOddDonorCorrection
