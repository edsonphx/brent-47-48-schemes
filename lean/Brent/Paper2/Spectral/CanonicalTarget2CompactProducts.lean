import Brent.Paper2.Spectral.CanonicalTarget2CompactData
import Brent.Paper2.Spectral.CanonicalTargetNormalization

/-! Polynomial certificates for the original target-2 normalization.
The three products are checked before using the certified inverse transport.
-/

namespace Brent.Paper2.Spectral.CanonicalTargets.CompactTwo
open Nonlinear.PhysicalSource (H0 H1 Hpoly flipT oddSign columnSign)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem fin8_ext {α : Type*} {f g : Fin 8 → α}
    (h0 : f 0 = g 0)
    (h1 : f 1 = g 1)
    (h2 : f 2 = g 2)
    (h3 : f 3 = g 3)
    (h4 : f 4 = g 4)
    (h5 : f 5 = g 5)
    (h6 : f 6 = g 6)
    (h7 : f 7 = g 7)
    : f = g := by
  funext i
  fin_cases i <;> assumption



theorem determinant_factor (A T s r : K) :
    Nonlinear.SmallDet.det4 (gradeBlock (target A T s r 2 0) 0) =
      D A T s r * (-A*s*(A+1)^2*(A+T^2)^2/8) := by
  simp [D,gradeBlock,target,alternate,allSlices,colOrder,E,H,base,Hpoly,H0,H1,
    Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,
    Nonlinear.SmallDet.det4,Nonlinear.SmallDet.det3,
    Matrix.submatrix_apply,Matrix.sub_apply,Fin.sum_univ_four,
    Fin.ofNat,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem D_ne_zero (A T s r : K) (hu : unitOpen A T s r 2) : D A T s r ≠ 0 := by
  intro hd
  have h := hu (0 : Fin 2)
  rw [determinant_factor,hd,zero_mul] at h
  exact h rfl

theorem K0_product (A T s r : K) :
    K0 A T s r * target A T s r 2 0 =
      D A T s r • target A T s r 2 1 := by
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      Matrix.smul_apply,smul_eq_mul] <;>
    simp [K0,D,target,alternate,allSlices,colOrder,E,H,base,Hpoly,H0,H1,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,
      Matrix.add_apply,Matrix.sub_apply,Fin.ofNat] <;>
    (generalize hk : A + T^2 = k; ring)

theorem K1_product (A T s r : K) :
    K1 A T s r * target A T s r 2 0 =
      D A T s r • target A T s r 2 2 := by
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      Matrix.smul_apply,smul_eq_mul] <;>
    simp [K1,D,target,alternate,allSlices,colOrder,E,H,base,Hpoly,H0,H1,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,
      Matrix.add_apply,Matrix.sub_apply,Fin.ofNat] <;>
    (generalize hk : A + T^2 = k; ring)

theorem K2_product (A T s r : K) :
    K2 A T s r * target A T s r 2 0 =
      D A T s r • target A T s r 2 3 := by
  apply fin8_ext
  all_goals apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
      Matrix.smul_apply,smul_eq_mul] <;>
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,base,Hpoly,H0,H1,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,
      Matrix.add_apply,Matrix.sub_apply,Fin.ofNat] <;>
    (generalize hk : A + T^2 = k; ring)

theorem numerator_product (A T s r : K) (h : Fin 3) :
    numerator A T s r h * target A T s r 2 0 =
      D A T s r • target A T s r 2 h.succ := by
  fin_cases h
  · exact K0_product A T s r
  · exact K1_product A T s r
  · exact K2_product A T s r

theorem normalized_eq (A T s r : K) (hu : unitOpen A T s r 2) (h : Fin 3) :
    normalized A T s r 2 h = (D A T s r)⁻¹ • numerator A T s r h :=
  normalized_eq_of_scaled_product A T s r 2 h (numerator A T s r h)
    (D A T s r) hu (D_ne_zero A T s r hu) (numerator_product A T s r h)

end Brent.Paper2.Spectral.CanonicalTargets.CompactTwo
