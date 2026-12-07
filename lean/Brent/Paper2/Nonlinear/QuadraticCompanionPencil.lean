import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Affine determinants from an exact pair of quadratic companion blocks.

The determinant calculation uses two identical two-dimensional blocks.
A supplied invertible change of basis transports the result over every
commutative coefficient ring. The inverse determinant is recovered in
a domain by cancelling the square of the formal affine denominator.
-/
namespace Brent.Paper2.Nonlinear.QuadraticCompanionPencil

variable {R : Type*} [CommRing R]
abbrev M4 := Matrix (Fin 4) (Fin 4) R

def doubledCompanion (s b : R) : M4 (R:=R) :=
  !![0,-b,0,0; 1,s,0,0; 0,0,0,-b; 0,0,1,s]

/-- The two equal companion blocks contribute the same quadratic. -/
theorem affine_companion_det (s b c : R) :
    (1+c • doubledCompanion s b).det=(1+c*s+c^2*b)^2 := by
  let B : Matrix (Fin 2) (Fin 2) R := !![1,-c*b; c,1+c*s]
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  have hblocks : (1+c • doubledCompanion s b).submatrix e e=
      Matrix.fromBlocks B 0 0 B := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      simp [B,e,doubledCompanion,Matrix.submatrix_apply,
        Matrix.smul_apply,smul_eq_mul,finSumFinEquiv,Fin.castAdd,Fin.natAdd]
  rw [← Matrix.det_submatrix_equiv_self e,hblocks,Matrix.det_fromBlocks_zero₂₁]
  simp [B,Matrix.det_fin_two]
  ring

/-- The unit determinant of the supplied basis justifies cancellation
over an arbitrary commutative ring; no domain assumption is used. -/
theorem affine_det_of_similarity (A S : M4 (R:=R)) (s b c : R)
    (hS : IsUnit S.det) (hAS : A*S=S*doubledCompanion s b) :
    (1+c • A).det=(1+c*s+c^2*b)^2 := by
  have h : (1+c • A)*S=S*(1+c • doubledCompanion s b) := by
    simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,
      Matrix.mul_smul,hAS]
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul,Matrix.det_mul,affine_companion_det] at hd
  apply hS.mul_right_cancel
  exact hd.trans (mul_comm _ _)

/-- Three constant coefficient identities give the complete affine
inverse relation without expanding any matrix entries. -/
theorem affine_mul_of_coefficients (A B C D : M4 (R:=R)) (s b c : R)
    (h0 : A*C=1) (h1 : A*D+B*C=s • (1 : M4 (R:=R)))
    (h2 : B*D=b • (1 : M4 (R:=R))) :
    (A+c • B)*(C+c • D)=(1+c*s+c^2*b) • (1 : M4 (R:=R)) := by
  calc
    _ = A*C+c • (A*D+B*C)+c^2 • (B*D) := by
      simp only [add_mul,mul_add,Matrix.smul_mul,Matrix.mul_smul,
        smul_add,smul_smul,pow_two]
      abel
    _ = _ := by
      simp [h0,h1,h2,smul_smul,add_smul]

section Domain
variable [IsDomain R]

/-- Cancellation occurs only while the scalar polynomial is nonzero.
The reciprocal constant is supplied as an exact ring identity. -/
theorem inverse_det_of_scalar_product (H J : M4 (R:=R)) (q d e : R)
    (hq : q≠0) (hHJ : H*J=q • (1 : M4 (R:=R)))
    (hH : H.det=d*q^2) (hde : d*e=1) :
    J.det=e*q^2 := by
  have hd := congrArg Matrix.det hHJ
  simp only [Matrix.det_mul,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one,hH] at hd
  have hed : e*d=1 := by simpa only [mul_comm] using hde
  apply mul_left_cancel₀ (pow_ne_zero 2 hq)
  calc
    q^2*J.det=(e*d)*(q^2*J.det) := by rw [hed,one_mul]
    _ = e*(d*q^2*J.det) := by ring
    _ = e*q^4 := by rw [hd]
    _ = q^2*(e*q^2) := by ring

end Domain
end Brent.Paper2.Nonlinear.QuadraticCompanionPencil
