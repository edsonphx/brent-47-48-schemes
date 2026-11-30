import Brent.Paper2.Nonlinear.PfaffianAdjugate

/-! Root reference identities (C191, equation 11). This version
is valid over an arbitrary coefficient ring, and explicitly uses
the supplied reference inverse and quadratic identity. -/
namespace Brent.Paper2.Nonlinear.AffineReferenceInverse
variable {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]
abbrev M := Matrix n n K

def q (s p c : K) := 1+c*s+c*c*p
def H (A R : M) (c : K) : M := (1+c • A)*R
def J (A Ri : M) (s c : K) : M :=
  Ri*((1+c*s) • (1 : M)-c • A)

theorem numerator (A : M) (s p c : K)
    (ha : A*A=s • A-p • (1 : M)) :
    (1+c • A)*((1+c*s) • (1 : M)-c • A)=q s p c • (1 : M) := by
  simp only [Matrix.add_mul,Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_sub,smul_smul,ha]
  unfold q
  module

theorem numerator_right (A : M) (s p c : K)
    (ha : A*A=s • A-p • (1 : M)) :
    ((1+c*s) • (1 : M)-c • A)*(1+c • A)=q s p c • (1 : M) := by
  simp only [Matrix.sub_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_one,smul_add,smul_sub,smul_smul,ha]
  unfold q
  module

theorem left (A R Ri : M) (s p c : K)
    (ha : A*A=s • A-p • (1 : M)) (hR : R*Ri=1) :
    H A R c*J A Ri s c=q s p c • (1 : M) := by
  unfold H J
  calc
    _ = (1+c • A)*(R*Ri)*((1+c*s) • (1 : M)-c • A) := by noncomm_ring
    _ = _ := by rw [hR,mul_one,numerator A s p c ha]

theorem right (A R Ri : M) (s p c : K)
    (ha : A*A=s • A-p • (1 : M)) (hR : Ri*R=1) :
    J A Ri s c*H A R c=q s p c • (1 : M) := by
  unfold H J
  calc
    _ = Ri*(((1+c*s) • (1 : M)-c • A)*(1+c • A))*R := by noncomm_ring
    _ = _ := by
      rw [numerator_right A s p c ha,Matrix.mul_smul,Matrix.mul_one,
        Matrix.smul_mul,hR]

theorem linear_numerator (A R Ri : M) (s p : K)
    (ha : A*A=s • A-p • (1 : M)) (hR : R*Ri=1) :
    (A*R)*(Ri*(s • (1 : M)-A))=p • (1 : M) := by
  calc
    _ = A*(R*Ri)*(s • (1 : M)-A) := by noncomm_ring
    _ = A*(s • (1 : M)-A) := by rw [hR,mul_one]
    _ = _ := by rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,ha]; abel

theorem J1_of_unit (A R Ri Ui : M) (s p : K)
    (ha : A*A=s • A-p • (1 : M)) (hR : R*Ri=1)
    (hU : Ui*(A*R)=1) :
    Ri*(s • (1 : M)-A)=p • Ui := by
  have h := congrArg (fun X : M => Ui*X) (linear_numerator A R Ri s p ha hR)
  rw [← Matrix.mul_assoc,hU,Matrix.one_mul,Matrix.mul_smul,Matrix.mul_one] at h
  exact h

end Brent.Paper2.Nonlinear.AffineReferenceInverse
