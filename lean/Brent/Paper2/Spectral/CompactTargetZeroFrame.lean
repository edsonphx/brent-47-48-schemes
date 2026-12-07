import Brent.Paper2.Spectral.CompactTargetZeroData

/-! Sparse two-sided frames for the original physical target-zero slices.
The polynomial entries are certified once; later normalization proofs transport
these equalities without expanding the physical adjugates. -/

namespace Brent.Paper2.Spectral.CanonicalTargets.CompactZero
open Nonlinear.PhysicalSource (H0 H1 Hpoly flip flipT oddSign columnSign)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def leftFrame (A T s r : K) : Matrix (Fin 4) (Fin 4) K :=
  let k := A+T^2
  !![(A+1)*k*r*(s-1),(A+1)*k*(r+1),0,0;
    -k*s*(r+1),k*(s-1),0,0;
    0,0,r*(s-1),r+1;
    0,0,T*s*(r+1),-T*(s-1)]

def rightFrame (A T s r : K) : Matrix (Fin 4) (Fin 4) K :=
  let k := A+T^2
  !![2*A*(A*s+T),2*A*k*(T+r),-A*k,0;
    -2*A*s*(T*r+1),2*r*k*(A+T*s),0,r*(A+1);
    4*A*s*(A+1)*k,0,-2*A*k*(A+T*s),-2*A*(A+1)*(T+r);
    0,4*r*s*(A+1)*k^2,-2*A*k*s*(T*r+1),2*r*(A+1)*(A*s+T)]

def coefficients (A T : K) (h : Fin 4) : Fin 4 → K :=
  ![![1,0,A-T,A*(T+1)],![0,1,T+1,T-A],
    ![1,0,A+T,A*(T-1)],![0,1,1-T,A+T]] h

theorem H0_frame (A T s r : K) :
    H0 (base A T s r) = (8 : K)⁻¹ •
      (leftFrame A T s r * Matrix.diagonal (coefficients A T 0) *
        rightFrame A T s r) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [H0,base,leftFrame,rightFrame,coefficients,
      Fin.sum_univ_four] <;> ring

theorem H1_frame (A T s r : K) :
    H1 (base A T s r) = (8 : K)⁻¹ •
      (leftFrame A T s r * Matrix.diagonal (coefficients A T 1) *
        rightFrame A T s r) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [H1,base,leftFrame,rightFrame,coefficients,
      Fin.sum_univ_four] <;> ring

theorem H2_frame (A T s r : K) :
    Hpoly (base A T s r) 2 = (8 : K)⁻¹ •
      (leftFrame A T s r * Matrix.diagonal (coefficients A T 2) *
        rightFrame A T (-s) (-r)) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [Hpoly,H0,base,flipT,oddSign,columnSign,leftFrame,rightFrame,
      coefficients,Fin.sum_univ_four] <;> ring

theorem H3_frame (A T s r : K) :
    Hpoly (base A T s r) 3 = (8 : K)⁻¹ •
      (leftFrame A T s r * Matrix.diagonal (coefficients A T 3) *
        rightFrame A T (-s) (-r)) := by
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]
  fin_cases i <;> fin_cases j <;>
    simp [Hpoly,H1,base,flipT,oddSign,columnSign,leftFrame,rightFrame,
      coefficients,Fin.sum_univ_four] <;> ring

theorem reference_frame (A T s r : K) :
    H0 (base A T s r) + H1 (base A T s r) = (8 : K)⁻¹ •
      (leftFrame A T s r * Matrix.diagonal (referenceCoefficients A T) *
        rightFrame A T s r) := by
  rw [H0_frame, H1_frame, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add,
    Matrix.diagonal_add]
  have hc : (fun i => coefficients A T 0 i + coefficients A T 1 i) =
      referenceCoefficients A T := by
    ext i
    fin_cases i <;> simp [coefficients, referenceCoefficients] <;> ring
  rw [hc]

theorem leftFrame_det (A T s r : K) :
    (leftFrame A T s r).det =
      -((A+1)*(A+T^2)^2*T*((r+s)*(r*s+1))^2) := by
  rw [← Nonlinear.SmallDet.det4_eq]
  simp [leftFrame, Nonlinear.SmallDet.det4, Nonlinear.SmallDet.det3,
    Matrix.submatrix_apply, Fin.sum_univ_four, Fin.succAbove, Fin.succ, Fin.castSucc]
  ring

end Brent.Paper2.Spectral.CanonicalTargets.CompactZero
