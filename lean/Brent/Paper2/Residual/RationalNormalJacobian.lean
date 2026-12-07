import Brent.Paper2.Residual.RationalNormalData
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Module

/-! Linearity of the original rational normal residual. The matrix assembled
from its coordinate directions represents the same map on every vector.
All inverse matrices and receiving coefficients are fixed original data;
no nonsingularity assumption is needed for these linear identities. -/
namespace Brent.Paper2.Residual.RationalAnchor
open scoped BigOperators
open Brent.Paper2.Spectral.TransferJacobian
open Brent.Paper2.Nonlinear.Receiving

theorem dRef_add (v w : Fin 64 → Rat) : dRef (v+w)=dRef v+dRef w := by
  ext i j
  simp only [dRef,unpack,Pi.add_apply]
  split_ifs <;> simp

theorem dRef_smul (a : Rat) (v : Fin 64 → Rat) : dRef (a • v)=a • dRef v := by
  ext i j
  simp only [dRef,unpack,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem dRawGen_add (v w : Fin 64 → Rat) :
    dRawGen (v+w)=dRawGen v+dRawGen w := by
  ext i j
  simp only [dRawGen,unpack,Pi.add_apply]
  split_ifs <;> simp

theorem dRawGen_smul (a : Rat) (v : Fin 64 → Rat) :
    dRawGen (a • v)=a • dRawGen v := by
  ext i j
  simp only [dRawGen,unpack,Pi.smul_apply,smul_eq_mul]
  split_ifs <;> simp

theorem dGen_add (v w : Fin 64 → Rat) (g : Fin 2) :
    dGen (v+w) g=dGen v g+dGen w g := by
  simp only [dGen,cache_eq,dRawGen_add,dRef_add,Matrix.mul_add,Matrix.add_mul,
    Matrix.sub_mul,smul_sub,smul_add]
  module

theorem dGen_smul (a : Rat) (v : Fin 64 → Rat) (g : Fin 2) :
    dGen (a • v) g=a • dGen v g := by
  simp only [dGen,cache_eq,dRawGen_smul,dRef_smul,Matrix.mul_smul,
    ← smul_sub,Matrix.smul_mul]
  exact smul_comm (sign g) a _

theorem dBasis_add (v w : Fin 64 → Rat) (g : Fin 2) (n : Nat) :
    dBasis (v+w) g n=dBasis v g n+dBasis w g n := by
  induction n with
  | zero => simp only [dBasis,dRef_add,smul_add]
  | succ n ih =>
    simp only [dBasis,cache_eq,dGen_add,ih,Matrix.add_mul,Matrix.mul_add]
    module

theorem dBasis_smul (a : Rat) (v : Fin 64 → Rat) (g : Fin 2) (n : Nat) :
    dBasis (a • v) g n=a • dBasis v g n := by
  induction n with
  | zero =>
    simp only [dBasis,dRef_smul]
    exact smul_comm (sign g) a _
  | succ n ih =>
    simp only [dBasis,cache_eq,dGen_smul,ih,Matrix.smul_mul,
      Matrix.mul_smul,smul_add]

theorem rawVelocity_add (v w : Fin 64 → Rat) (g : Fin 2) (k : I) :
    rawVelocity (v+w) g k=rawVelocity v g k+rawVelocity w g k := by
  simp only [rawVelocity,cache_eq,dBasis_add,smul_add,Finset.sum_add_distrib]

theorem rawVelocity_smul (a : Rat) (v : Fin 64 → Rat) (g : Fin 2) (k : I) :
    rawVelocity (a • v) g k=a • rawVelocity v g k := by
  simp only [rawVelocity,cache_eq,dBasis_smul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact smul_comm (coefficients g k j) a _

theorem totalDelta_add (v w : Fin 64 → Rat) (k : I) :
    totalDelta (v+w) k=totalDelta v k+totalDelta w k := by
  funext i
  simp only [totalDelta,rawVelocity_add,packed,Matrix.add_apply,Pi.add_apply]
  module

theorem totalDelta_smul (a : Rat) (v : Fin 64 → Rat) (k : I) :
    totalDelta (a • v) k=a • totalDelta v k := by
  funext i
  simp only [totalDelta,rawVelocity_smul,packed,Matrix.add_apply,
    Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,mul_add]

theorem correction_add (v w : Fin 64 → Rat) (k : I) :
    correction (v+w) k=correction v k+correction w k := by
  have h : (fun j : Fin 8 => -totalDelta (v+w) k (pairRows j))=
      (fun j : Fin 8 => -totalDelta v k (pairRows j))+
      (fun j : Fin 8 => -totalDelta w k (pairRows j)) := by
    funext j
    simp only [totalDelta_add,Pi.add_apply,neg_add]
  unfold correction
  rw [h,Matrix.mulVec_add]

theorem correction_smul (a : Rat) (v : Fin 64 → Rat) (k : I) :
    correction (a • v) k=a • correction v k := by
  have h : (fun j : Fin 8 => -totalDelta (a • v) k (pairRows j))=
      a • (fun j : Fin 8 => -totalDelta v k (pairRows j)) := by
    funext j
    simp only [totalDelta_smul,Pi.smul_apply,smul_eq_mul,neg_mul,mul_neg]
  unfold correction
  rw [h,Matrix.mulVec_smul]

theorem residualOf_add (v w : Fin 64 → Rat) (i : Fin 144) :
    residualOf (v+w) i=residualOf v i+residualOf w i := by
  dsimp only [residualOf]
  rw [totalDelta_add,correction_add,Matrix.mulVec_add]
  simp only [Pi.add_apply]
  module

theorem residualOf_smul (a : Rat) (v : Fin 64 → Rat) (i : Fin 144) :
    residualOf (a • v) i=a*residualOf v i := by
  dsimp only [residualOf]
  rw [totalDelta_smul,correction_smul,Matrix.mulVec_smul]
  simp only [Pi.smul_apply,smul_eq_mul,mul_add]

def residualLinearMap (i : Fin 144) : (Fin 64 → Rat) →ₗ[Rat] Rat where
  toFun v := residualOf v i
  map_add' v w := residualOf_add v w i
  map_smul' a v := residualOf_smul a v i

theorem coordinate_expansion (v : Fin 64 → Rat) :
    v=∑ j : Fin 64, v j • coordinate j := by
  funext k
  simp [coordinate,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem jacobian_entry (i : Fin 144) (j : Fin 64) :
    jacobian i j=residualOf (coordinate j) i := by
  simp [jacobian,Array.getD,Fin.isLt]

/-- The original assembled matrix is exactly the original residual map,
including all coefficient corrections and the selected row ordering. -/
theorem residualOf_eq_jacobian (v : Fin 64 → Rat) (i : Fin 144) :
    residualOf v i=jacobian.mulVec v i := by
  calc
    _ = residualLinearMap i (∑ j : Fin 64, v j • coordinate j) := by
      rw [← coordinate_expansion]
      rfl
    _ = ∑ j : Fin 64, v j*residualOf (coordinate j) i := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul]
      rfl
    _ = jacobian.mulVec v i := by
      simp only [Matrix.mulVec,dotProduct,jacobian_entry]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

end Brent.Paper2.Residual.RationalAnchor
