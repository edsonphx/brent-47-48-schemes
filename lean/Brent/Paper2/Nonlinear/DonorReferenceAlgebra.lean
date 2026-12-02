import Brent.Paper2.Nonlinear.DonorPolynomialBinding
import Brent.Paper2.Nonlinear.DonorReferenceDeterminant
import Brent.Paper2.Spectral.CanonicalTargets
import Brent.Paper2.Nonlinear.ReceivingMap

/-! Original donor reference algebra. The physical gauge, adjugate,
and reference inverse are independent of the three donor word identities.
All declarations retain their original namespaces and statements. -/
set_option Elab.async false
namespace Brent.Paper2.Nonlinear.DonorAlgebra

open PhysicalSource DonorPolynomial
open Spectral.CanonicalTargets (adj4 adj4_eq)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def P8 (b : Base K) (h : Fin 4) : M8 (K:=K) := graded b h P

def J8 (b : Base K) : M8 (K:=K) :=
  graded b 0 (fun x _ => adj4 (P x 1))

def delta (b : Base K) : K := (P b 1).det

def leftWeight (b : Base K) (i : Fin 8) : K :=
  (if i.val<4 then 1 else -1)*rowScale b (Fin.ofNat 4 i.val)/denominator b

def rightWeight (b : Base K) (i : Fin 8) : K :=
  colScale b (Fin.ofNat 4 i.val)

def leftGauge (b : Base K) : M8 (K:=K) := Matrix.diagonal (leftWeight b)
def rightGauge (b : Base K) : M8 (K:=K) := Matrix.diagonal (rightWeight b)
def leftInverse (b : Base K) : M8 (K:=K) :=
  Matrix.diagonal (fun i => (leftWeight b i)⁻¹)
def rightInverse (b : Base K) : M8 (K:=K) :=
  Matrix.diagonal (fun i => (rightWeight b i)⁻¹)

theorem leftWeight_ne (b : Base K) (u : UnitOpen b) (i : Fin 8) :
    leftWeight b i≠0 := by
  unfold leftWeight
  split <;> simp [rowScale_ne b u,denominator_ne b u]

theorem rightWeight_ne (b : Base K) (u : UnitOpen b) (i : Fin 8) :
    rightWeight b i≠0 := colScale_ne b u _

theorem diagonal_right (a : Fin 8 → K) (ha : ∀ i, a i≠0) :
    Matrix.diagonal a*Matrix.diagonal (fun i => (a i)⁻¹)=1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.diagonal_apply,Matrix.one_apply,ha]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

theorem diagonal_left (a : Fin 8 → K) (ha : ∀ i, a i≠0) :
    Matrix.diagonal (fun i => (a i)⁻¹)*Matrix.diagonal a=1 := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.diagonal_apply,Matrix.one_apply,ha]
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]

theorem left_right (b : Base K) (u : UnitOpen b) :
    leftGauge b*leftInverse b=1 := diagonal_right _ (leftWeight_ne b u)
theorem left_left (b : Base K) (u : UnitOpen b) :
    leftInverse b*leftGauge b=1 := diagonal_left _ (leftWeight_ne b u)
theorem right_right (b : Base K) (u : UnitOpen b) :
    rightGauge b*rightInverse b=1 := diagonal_right _ (rightWeight_ne b u)
theorem right_left (b : Base K) (u : UnitOpen b) :
    rightInverse b*rightGauge b=1 := diagonal_left _ (rightWeight_ne b u)

/-- This is the actual common left/right gauge, not a numerical
change of basis fitted to an anchor. -/
theorem physical_factor (b : Base K) (u : UnitOpen b) (h : Fin 4) :
    D b h=leftGauge b*P8 b h*rightGauge b := by
  ext i j
  have hp := reduced_binding b u h (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  have hm := reduced_binding (flip b) u.flip h
    (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  rw [rowScale_flip,colScale_flip,denominator_flip] at hm
  by_cases hg : (i.val/4+j.val/4)%2=h.val/2
  · by_cases hi : i.val<4
    · simp [D,P8,graded,hg,hi,leftGauge,rightGauge,leftWeight,rightWeight,
        Matrix.mul_diagonal,Matrix.diagonal_mul]
      field_simp [denominator_ne b u] <;> linear_combination -hp
    · simp [D,P8,graded,hg,hi,leftGauge,rightGauge,leftWeight,rightWeight,
        Matrix.mul_diagonal,Matrix.diagonal_mul]
      field_simp [denominator_ne b u] <;> linear_combination hm
  · simp [D,P8,graded,hg,leftGauge,rightGauge,Matrix.mul_diagonal,
      Matrix.diagonal_mul]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- Assemble the two polynomial reference adjugates using their
common determinant, which was established over the full field. -/
theorem adj_right (b : Base K) : P8 b 1*J8 b=delta b • (1 : M8) := by
  ext i j
  have hp := congrArg (fun A : M4 => A (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (Matrix.mul_adjugate (P b 1))
  have hm := congrArg (fun A : M4 => A (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val))
    (Matrix.mul_adjugate (P (flip b) 1))
  rw [← adj4_eq] at hp hm
  rw [← DonorReferenceDeterminant.reference_det_flip b] at hm
  fin_cases i <;> fin_cases j <;>
    norm_num [P8,J8,delta,graded,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.one_apply,Fin.sum_univ_succ,Fin.ofNat] at hp hm ⊢ <;>
    first | exact hp | exact hm | rfl

def invP (b : Base K) : M8 (K:=K) := (delta b)⁻¹ • J8 b

theorem invP_right (b : Base K) (hδ : delta b≠0) :
    P8 b 1*invP b=1 := by
  rw [invP,Matrix.mul_smul,adj_right,smul_smul,inv_mul_cancel₀ hδ,one_smul]

/-- Explicit inverse of the original even donor reference. -/
theorem inverse_factor (b : Base K) (u : UnitOpen b) (hδ : delta b≠0) :
    Receiving.inv (D b 1)=rightInverse b*invP b*leftInverse b := by
  apply Receiving.inv_of_right
  rw [physical_factor b u 1]
  calc
    _ = leftGauge b*(P8 b 1*(rightGauge b*rightInverse b)*invP b)*
        leftInverse b := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [right_right b u,mul_one,invP_right b hδ,mul_one,left_right b u]

theorem raw_word (b : Base K) (u : UnitOpen b) (hδ : delta b≠0)
    (h k : Fin 4) :
    D b h*Receiving.inv (D b 1)*D b k=
      leftGauge b*(P8 b h*invP b*P8 b k)*rightGauge b := by
  rw [inverse_factor b u hδ,physical_factor b u h,physical_factor b u k]
  calc
    _ = leftGauge b*(P8 b h*(rightGauge b*rightInverse b)*invP b*
      (leftInverse b*leftGauge b)*P8 b k)*rightGauge b := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [right_right b u,left_left b u,mul_one,mul_one]

theorem reference_right (b : Base K) (u : UnitOpen b) (hδ : delta b≠0) :
    D b 1*Receiving.inv (D b 1)=1 := by
  rw [inverse_factor b u hδ,physical_factor b u 1]
  calc
    _ = leftGauge b*(P8 b 1*(rightGauge b*rightInverse b)*invP b)*
        leftInverse b := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [right_right b u,mul_one,invP_right b hδ,mul_one,left_right b u]

end Brent.Paper2.Nonlinear.DonorAlgebra

namespace Brent.Paper2.Nonlinear.Receiving.CubicBalance
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def intertwiner (b : GraphBase K) : M8 (K:=K) :=
  D b.physical 2*inv (D b.physical 1)

end Brent.Paper2.Nonlinear.Receiving.CubicBalance
