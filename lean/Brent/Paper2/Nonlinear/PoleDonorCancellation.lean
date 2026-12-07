import Brent.Paper2.Nonlinear.CrossPoleWords
import Brent.Paper2.Nonlinear.PhysicalWeightedInverse

/-! Cancellation of the original eta quotient from the companion pole.
The normalized eta coefficient always occurs multiplied by the fixed
alternating reference. Donor commutation cancels Q before a source
polynomial is expanded. The remaining word contains only the original
boundary rows, donor matrices, and fixed reference gauge. -/
namespace Brent.Paper2.Nonlinear.Receiving.PoleDonorCancellation

open PhysicalSource ActualDonorCancellation ActualDonorDivision
open DonorDivisionActualCoefficients CubicBalance GraphReflection
open CrossComplement CrossPole
open DonorCompatibility (commute_smul commute_one)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The fixed-reference pole product after the actual eta quotient has
canceled. There is no etaMatrix or inverse of Q in this expression. -/
def boundaryPoleProduct (b : GraphBase K) (h : Fin 2) : M8 (K := K) :=
  (X b * Ba b h + Bc b h) * fixedGauge b

/-- All reference units needed below follow from the physical source
inverse and the original donor determinant. -/
theorem receiver_omega_units (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det ≠ 0) (hr : b.physical.r ≠ 0)
    (he : EtaDivisionData.etaDen b.physical ≠ 0) :
    (R b.physical 1).det ≠ 0 ∧ (Om b.physical).det ≠ 0 := by
  have h := PhysicalWeightedInverse.Lrow_nonzero b u hd hr he
  rw [Lrow, Matrix.det_mul, Matrix.det_transpose] at h
  exact mul_ne_zero_iff.mp h

/-- This product requires no Q-unit assumption and no reference-row
unit assumption beyond the original physical source exclusions. -/
theorem normalized_eta_fixedK (b : GraphBase K) (u : GraphOpen b)
    (hdelta : DonorAlgebra.delta b.physical ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (h : Fin 2) :
    (E b h * inv (D b.physical 1)) * fixedK b = boundaryPoleProduct b h := by
  have hd := donorRefUnit b u.physical hdelta
  have hX : Commute (E b h * inv (D b.physical 1)) (X b) :=
    (fullMix_norm_commute b u.physical hdelta (etaMatrix b) h).symm
  have hQ : Commute (E b h * inv (D b.physical 1)) (Q b) := by
    rw [Q, cache_eq]
    exact ((hX.mul_right hX).sub_right (commute_smul _ _ _ hX)).sub_right
      (commute_smul _ _ _ (commute_one _))
  have hdiv : Q b * E b h = X b * Ba b h + Bc b h :=
    actual_division b u hd (PhysicalWeightedInverse.Lrow_nonzero b u hd hr he)
      hr he h
  calc
    _ = ((E b h * inv (D b.physical 1)) * Q b) *
        D b.physical 1 * fixedGauge b := by simp only [fixedK, mul_assoc]
    _ = (Q b * (E b h * inv (D b.physical 1))) *
        D b.physical 1 * fixedGauge b := by rw [hQ.eq]
    _ = (Q b * E b h) * fixedGauge b := by
      simp only [mul_assoc, inv_left _ hd, mul_one]
    _ = boundaryPoleProduct b h := by rw [hdiv]; rfl

/-- The eta-linear slot with one additional donor operator also loses
its quotient before any inverse or determinant is expanded. -/
theorem normalized_eta_X_fixedK (b : GraphBase K) (u : GraphOpen b)
    (hdelta : DonorAlgebra.delta b.physical ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (h : Fin 2) :
    (E b h * inv (D b.physical 1)) * X b * fixedK b =
      X b * boundaryPoleProduct b h := by
  have hX := fullMix_norm_commute b u.physical hdelta (etaMatrix b) h
  change X b * (E b h * inv (D b.physical 1)) =
    (E b h * inv (D b.physical 1)) * X b at hX
  rw [← hX, mul_assoc, normalized_eta_fixedK b u hdelta hr he h]

/-- Exact binding of the first pole word to the original boundary
source. Both parity orientations use the same full physical matrices. -/
theorem poleM_source (b : GraphBase K) (u : GraphOpen b)
    (hdelta : DonorAlgebra.delta b.physical ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (h g k : Fin 2) :
    poleM (actualAxisData b h g k) =
      blockAt (Om b.physical * boundaryPoleProduct b h) g k := by
  have hd := donorRefUnit b u.physical hdelta
  obtain ⟨hR, hO⟩ := receiver_omega_units b u hd hr he
  have hK := fixedK_even b hd hR hO
  change block (Om b.physical) g *
    blockAt (E b h * inv (D b.physical 1)) g k * block (fixedK b) k = _
  rw [← blockAt_left_even _ _ (omega_even b.physical),
    ← blockAt_right_even _ _ hK, mul_assoc,
    normalized_eta_fixedK b u hdelta hr he h]

/-- Exact binding of the second pole word. The eta quotient and its
final donor-reference inverse cancel; the original X and fixedGauge remain. -/
theorem poleN_source (b : GraphBase K) (u : GraphOpen b)
    (hdelta : DonorAlgebra.delta b.physical ≠ 0)
    (hr : b.physical.r ≠ 0) (he : EtaDivisionData.etaDen b.physical ≠ 0)
    (h g k : Fin 2) :
    poleN (actualAxisData b h g k) =
      blockAt (Om b.physical * (X b * boundaryPoleProduct b h)) g k := by
  have hd := donorRefUnit b u.physical hdelta
  obtain ⟨hR, hO⟩ := receiver_omega_units b u hd hr he
  have hK := fixedK_even b hd hR hO
  have hX := even_X b hd
  change block (Om b.physical) g *
    blockAt (E b h * inv (D b.physical 1)) g k *
      block (X b) k * block (fixedK b) k = _
  rw [← blockAt_left_even _ _ (omega_even b.physical),
    ← blockAt_right_even _ _ hX, ← blockAt_right_even _ _ hK]
  simp only [mul_assoc]
  rw [← mul_assoc (E b h * inv (D b.physical 1)) (X b) (fixedK b),
    normalized_eta_X_fixedK b u hdelta hr he h]

end
end Brent.Paper2.Nonlinear.Receiving.PoleDonorCancellation
