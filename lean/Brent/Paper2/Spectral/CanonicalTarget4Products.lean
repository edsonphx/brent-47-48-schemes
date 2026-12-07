import Brent.Paper2.Spectral.CanonicalTarget4Data
import Brent.Paper2.Spectral.CanonicalTargetNormalization

/-! Exact products with the original fourth alternate reference.
The denominator is certified from its original determinant, then the three
polynomial products transport through the shared certified block inverse. -/

namespace Brent.Paper2.Spectral.CanonicalTargets.Compact4
open Nonlinear.PhysicalSource (H0 H1 Hpoly flipT oddSign columnSign)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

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
    Nonlinear.SmallDet.det4 (gradeBlock (target A T s r 4 0) 0) =
      D A T s r * (-A*(A+T^2)/64) := by
  simp [D,gradeBlock,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
    Matrix.sub_apply,
    Nonlinear.SmallDet.det4,Nonlinear.SmallDet.det3,
    Matrix.submatrix_apply,Fin.sum_univ_four,Fin.ofNat,Fin.succAbove,Fin.castSucc,Fin.succ]
  ring

theorem D_ne_zero (A T s r : K) (hu : unitOpen A T s r 4) : D A T s r ≠ 0 := by
  intro hD
  have h := hu 0
  rw [determinant_factor, hD, zero_mul] at h
  exact h rfl

/- The row certificates keep each kernel proof to eight scalar entries. -/

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row0 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (0 : Fin 8) = (D A T s r • target A T s r 4 1) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row1 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (1 : Fin 8) = (D A T s r • target A T s r 4 1) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row2 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (2 : Fin 8) = (D A T s r • target A T s r 4 1) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row3 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (3 : Fin 8) = (D A T s r • target A T s r 4 1) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row4 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (4 : Fin 8) = (D A T s r • target A T s r 4 1) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row5 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (5 : Fin 8) = (D A T s r • target A T s r 4 1) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row6 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (6 : Fin 8) = (D A T s r • target A T s r 4 1) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K0_product_row7 (A T s r : K) :
    (K0 A T s r * target A T s r 4 0) (7 : Fin 8) = (D A T s r • target A T s r 4 1) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K0, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

theorem K0_product (A T s r : K) :
    K0 A T s r * target A T s r 4 0 =
      D A T s r • target A T s r 4 1 := by
  apply fin8_ext
  · exact K0_product_row0 A T s r
  · exact K0_product_row1 A T s r
  · exact K0_product_row2 A T s r
  · exact K0_product_row3 A T s r
  · exact K0_product_row4 A T s r
  · exact K0_product_row5 A T s r
  · exact K0_product_row6 A T s r
  · exact K0_product_row7 A T s r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row0 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (0 : Fin 8) = (D A T s r • target A T s r 4 2) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row1 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (1 : Fin 8) = (D A T s r • target A T s r 4 2) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row2 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (2 : Fin 8) = (D A T s r • target A T s r 4 2) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row3 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (3 : Fin 8) = (D A T s r • target A T s r 4 2) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row4 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (4 : Fin 8) = (D A T s r • target A T s r 4 2) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row5 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (5 : Fin 8) = (D A T s r • target A T s r 4 2) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row6 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (6 : Fin 8) = (D A T s r • target A T s r 4 2) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K1_product_row7 (A T s r : K) :
    (K1 A T s r * target A T s r 4 0) (7 : Fin 8) = (D A T s r • target A T s r 4 2) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K1, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

theorem K1_product (A T s r : K) :
    K1 A T s r * target A T s r 4 0 =
      D A T s r • target A T s r 4 2 := by
  apply fin8_ext
  · exact K1_product_row0 A T s r
  · exact K1_product_row1 A T s r
  · exact K1_product_row2 A T s r
  · exact K1_product_row3 A T s r
  · exact K1_product_row4 A T s r
  · exact K1_product_row5 A T s r
  · exact K1_product_row6 A T s r
  · exact K1_product_row7 A T s r

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row0 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (0 : Fin 8) = (D A T s r • target A T s r 4 3) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row1 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (1 : Fin 8) = (D A T s r • target A T s r 4 3) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row2 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (2 : Fin 8) = (D A T s r • target A T s r 4 3) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row3 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (3 : Fin 8) = (D A T s r • target A T s r 4 3) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row4 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (4 : Fin 8) = (D A T s r • target A T s r 4 3) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row5 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (5 : Fin 8) = (D A T s r • target A T s r 4 3) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row6 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (6 : Fin 8) = (D A T s r • target A T s r 4 3) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row7 (A T s r : K) :
    (K2 A T s r * target A T s r 4 0) (7 : Fin 8) = (D A T s r • target A T s r 4 3) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, zero_add, Matrix.smul_apply, smul_eq_mul] <;>
    simp [K2, D, target, alternate, allSlices, colOrder, E, H, Hpoly, H0, H1, base,
      Nonlinear.PhysicalSource.flip, flipT, oddSign, columnSign,
      Matrix.sub_apply, Fin.ofNat] <;> ring

theorem K2_product (A T s r : K) :
    K2 A T s r * target A T s r 4 0 =
      D A T s r • target A T s r 4 3 := by
  apply fin8_ext
  · exact K2_product_row0 A T s r
  · exact K2_product_row1 A T s r
  · exact K2_product_row2 A T s r
  · exact K2_product_row3 A T s r
  · exact K2_product_row4 A T s r
  · exact K2_product_row5 A T s r
  · exact K2_product_row6 A T s r
  · exact K2_product_row7 A T s r

theorem scaled_product (A T s r : K) (h : Fin 3) :
    numerator A T s r h * target A T s r 4 0 =
      D A T s r • target A T s r 4 h.succ := by
  fin_cases h
  · exact K0_product A T s r
  · exact K1_product A T s r
  · exact K2_product A T s r

theorem normalized_eq (A T s r : K) (hu : unitOpen A T s r 4) (h : Fin 3) :
    normalized A T s r 4 h = (D A T s r)⁻¹ • numerator A T s r h :=
  normalized_eq_of_scaled_product A T s r 4 h _ _ hu
    (D_ne_zero A T s r hu) (scaled_product A T s r h)

end Brent.Paper2.Spectral.CanonicalTargets.Compact4
