import Brent.Paper2.Nonlinear.PfaffianAdjugate
import Mathlib.Tactic.Module

/-! Root reference identities (C191, equation 11). This version
is valid over an arbitrary coefficient ring, and explicitly uses
the supplied reference inverse and quadratic identity. -/
namespace Brent.Paper2.Nonlinear.AffineReferenceInverse
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
abbrev M := Matrix n n K
local notation "Mat" => M (K := K) (n := n)

def q (s p c : K) := 1+c*s+c*c*p
def H (A R : Mat) (c : K) : Mat := (1+c • A)*R
def J (A Ri : Mat) (s c : K) : Mat :=
  Ri*((1+c*s) • (1 : Mat)-c • A)

theorem numerator (A : Mat) (s p c : K)
    (ha : A*A=s • A-p • (1 : Mat)) :
    (1+c • A)*((1+c*s) • (1 : Mat)-c • A)=q s p c • (1 : Mat) := by
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,ha]
  unfold q
  module

theorem numerator_right (A : Mat) (s p c : K)
    (ha : A*A=s • A-p • (1 : Mat)) :
    ((1+c*s) • (1 : Mat)-c • A)*(1+c • A)=q s p c • (1 : Mat) := by
  simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,ha]
  unfold q
  module

theorem left (A R Ri : Mat) (s p c : K)
    (ha : A*A=s • A-p • (1 : Mat)) (hR : R*Ri=1) :
    H A R c*J A Ri s c=q s p c • (1 : Mat) := by
  unfold H J
  calc
    _ = (1+c • A)*(R*Ri)*((1+c*s) • (1 : Mat)-c • A) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR,mul_one,numerator A s p c ha]

theorem right (A R Ri : Mat) (s p c : K)
    (ha : A*A=s • A-p • (1 : Mat)) (hR : Ri*R=1) :
    J A Ri s c*H A R c=q s p c • (1 : Mat) := by
  unfold H J
  calc
    _ = Ri*(((1+c*s) • (1 : Mat)-c • A)*(1+c • A))*R := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [numerator_right A s p c ha,Matrix.mul_smul,Matrix.mul_one,
        Matrix.smul_mul,hR]

theorem linear_numerator (A R Ri : Mat) (s p : K)
    (ha : A*A=s • A-p • (1 : Mat)) (hR : R*Ri=1) :
    (A*R)*(Ri*(s • (1 : Mat)-A))=p • (1 : Mat) := by
  calc
    _ = A*(R*Ri)*(s • (1 : Mat)-A) := by simp only [Matrix.mul_assoc]
    _ = A*(s • (1 : Mat)-A) := by rw [hR,mul_one]
    _ = _ := by rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,ha]; abel

theorem J1_of_unit (A R Ri Ui : Mat) (s p : K)
    (ha : A*A=s • A-p • (1 : Mat)) (hR : R*Ri=1)
    (hU : Ui*(A*R)=1) :
    Ri*(s • (1 : Mat)-A)=p • Ui := by
  calc
    Ri*(s • (1 : Mat)-A) = (Ui*(A*R))*(Ri*(s • (1 : Mat)-A)) := by
      rw [hU,one_mul]
    _ = Ui*((A*R)*(Ri*(s • (1 : Mat)-A))) := mul_assoc _ _ _
    _ = Ui*(p • (1 : Mat)) := by rw [linear_numerator A R Ri s p ha hR]
    _ = p • Ui := by rw [Matrix.mul_smul,Matrix.mul_one]

end Brent.Paper2.Nonlinear.AffineReferenceInverse
