import Brent.Paper2.Spectral.CompactTargetZeroProducts
import Brent.Paper2.Spectral.CanonicalTargetNormalization
import Brent.Paper2.Spectral.CompactTargetZeroPacking

/-! Exact transport from the compact polynomial numerators to the original
canonical target-zero normalization. No inverse entry is evaluated. -/
namespace Brent.Paper2.Spectral.CanonicalTargets.CompactZero
open Nonlinear.PhysicalSource (H0 H1 Hpoly)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem D_ne_zero (A T s r : K) (hu : unitOpen A T s r 0) : D A T s r ≠ 0 := by
  have href : gradeBlock (target A T s r 0 0) 0 =
      H0 (base A T s r) + H1 (base A T s r) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hdet := hu 0
  rw [Nonlinear.SmallDet.det4_eq, href] at hdet
  have hleft : (leftFrame A T s r).det ≠ 0 := by
    intro hz
    apply hdet
    rw [reference_frame, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, hz]
    simp
  rw [leftFrame_det] at hleft
  intro hd
  have hz : T = 0 ∨ A+1 = 0 ∨ r+s = 0 ∨ r*s+1 = 0 := by
    simpa only [D, mul_eq_zero, sq_eq_zero_iff, or_assoc] using hd
  rcases hz with hz | hz | hz | hz <;> simp [hz] at hleft

theorem scaled_product (A T s r : K) (h : Fin 3) :
    numerator A T s r h * target A T s r 0 0 =
      D A T s r • target A T s r 0 h.succ :=
  scaled_product_of_certificates A T s r
    (K0_product A T) (K1_product A T) (K2_product A T) h

theorem normalized_eq (A T s r : K) (hu : unitOpen A T s r 0) (h : Fin 3) :
    normalized A T s r 0 h = (D A T s r)⁻¹ • numerator A T s r h :=
  normalized_eq_of_scaled_product A T s r 0 h _ _ hu
    (D_ne_zero A T s r hu) (scaled_product A T s r h)

end Brent.Paper2.Spectral.CanonicalTargets.CompactZero
