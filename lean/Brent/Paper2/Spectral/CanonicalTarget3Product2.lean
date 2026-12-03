import Brent.Paper2.Spectral.CanonicalTarget3Data

/-! Exact compact product certificates, checked one matrix row at a time.
This bounds the number of large entry goals and proof terms held together.
All scalar products use the original canonical target polynomial entries.
-/
namespace Brent.Paper2.Spectral.CanonicalTargets.Compact3
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
open Nonlinear.PhysicalSource (H0 H1 Hpoly flipT oddSign columnSign)

private theorem fin8_ext {α : Type*} {f g : Fin 8 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3)
    (h4 : f 4 = g 4) (h5 : f 5 = g 5) (h6 : f 6 = g 6) (h7 : f 7 = g 7) : f = g := by
  funext i
  fin_cases i <;> assumption

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row0 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (0 : Fin 8) = (D A T s r • target A T s r 3 3) (0 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row1 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (1 : Fin 8) = (D A T s r • target A T s r 3 3) (1 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row2 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (2 : Fin 8) = (D A T s r • target A T s r 3 3) (2 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row3 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (3 : Fin 8) = (D A T s r • target A T s r 3 3) (3 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row4 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (4 : Fin 8) = (D A T s r • target A T s r 3 3) (4 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row5 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (5 : Fin 8) = (D A T s r • target A T s r 3 3) (5 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row6 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (6 : Fin 8) = (D A T s r • target A T s r 3 3) (6 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem K2_product_row7 (A T s r : K) :
    (K2 A T s r * target A T s r 3 0) (7 : Fin 8) = (D A T s r • target A T s r 3 3) (7 : Fin 8) := by
  apply fin8_ext
  all_goals
    simp only [Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_succ,
      Fin.sum_univ_zero,add_zero,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    simp [K2,D,target,alternate,allSlices,colOrder,E,H,Hpoly,H0,H1,base,
      Nonlinear.PhysicalSource.flip,flipT,oddSign,columnSign,Matrix.sub_apply,Fin.ofNat] <;> ring

theorem K2_product (A T s r : K) :
    K2 A T s r * target A T s r 3 0 = D A T s r • target A T s r 3 3 := by
  exact fin8_ext
    (K2_product_row0 A T s r)     (K2_product_row1 A T s r)
    (K2_product_row2 A T s r)     (K2_product_row3 A T s r)
    (K2_product_row4 A T s r)     (K2_product_row5 A T s r)
    (K2_product_row6 A T s r)     (K2_product_row7 A T s r)


end Brent.Paper2.Spectral.CanonicalTargets.Compact3
