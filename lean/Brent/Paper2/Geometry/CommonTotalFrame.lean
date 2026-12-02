import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-! Common-total compensation in the relative chart. The slice
matrices are rectangular: four first-mode slices, each flattened
into the remaining two modes. These identities hold over the
actual local ring and its nilpotent quotients. -/
namespace Brent.Paper2.Geometry.CommonTotalFrame
variable {K ι j : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]
abbrev M := Matrix ι ι K
abbrev Slice := Matrix ι j K

def correction (Pγ Pβi Lβ : M (K := K) (ι := ι)) : M (K := K) (ι := ι) :=
  (1-Pγ*Pβi)*Lβ
def receiverTop (Pγ Pβ : M (K := K) (ι := ι))
    (Z : Slice (K := K) (ι := ι) (j := j)) : Slice (K := K) (ι := ι) (j := j) :=
  (Pγ-Pβ)*Z
def receiverBottom (Lβi Pβ : M (K := K) (ι := ι))
    (Z : Slice (K := K) (ι := ι) (j := j)) : Slice (K := K) (ι := ι) (j := j) :=
  Lβi*(Pβ*Z)
def frame (C : M (K := K) (ι := ι))
    (t b : Slice (K := K) (ι := ι) (j := j)) : Slice (K := K) (ι := ι) (j := j) :=
  t+C*b

theorem annihilation (Pγ Pβ Pβi Lβ Lβi : M (K := K) (ι := ι))
    (Z : Slice (K := K) (ι := ι) (j := j))
    (hP : Pβi*Pβ=1) (hL : Lβ*Lβi=1) :
    frame (correction Pγ Pβi Lβ) (receiverTop Pγ Pβ Z)
      (receiverBottom Lβi Pβ Z)=0 := by
  have hc : correction Pγ Pβi Lβ*receiverBottom Lβi Pβ Z=
      (Pβ-Pγ)*Z := by
    unfold correction receiverBottom
    calc
      _ = (1-Pγ*Pβi)*((Lβ*Lβi)*(Pβ*Z)) := by simp [Matrix.mul_assoc]
      _ = (1-Pγ*Pβi)*(Pβ*Z) := by rw [hL,Matrix.one_mul]
      _ = ((1-Pγ*Pβi)*Pβ)*Z := by rw [Matrix.mul_assoc]
      _ = (Pβ-Pγ)*Z := by
        rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hP,Matrix.mul_one]
  unfold frame receiverTop
  rw [hc,Matrix.sub_mul,Matrix.sub_mul]
  abel

theorem target (Pγ Pβ Pβi Lβ Lβi : M (K := K) (ι := ι))
    (H N : Slice (K := K) (ι := ι) (j := j))
    (hP : Pβi*Pβ=1) (hL : Lβ*Lβi=1) :
    frame (correction Pγ Pβi Lβ) (H-Pβ*N) (Lβi*(Pβ*N))=H-Pγ*N := by
  have hc : correction Pγ Pβi Lβ*(Lβi*(Pβ*N))=(Pβ-Pγ)*N := by
    unfold correction
    calc
      _ = (1-Pγ*Pβi)*((Lβ*Lβi)*(Pβ*N)) := by simp [Matrix.mul_assoc]
      _ = (1-Pγ*Pβi)*(Pβ*N) := by rw [hL,Matrix.one_mul]
      _ = ((1-Pγ*Pβi)*Pβ)*N := by rw [Matrix.mul_assoc]
      _ = (Pβ-Pγ)*N := by
        rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hP,Matrix.mul_one]
  unfold frame
  rw [hc,Matrix.sub_mul]
  abel

theorem donor (Pγ Pβ Pβi Lβ Lβi : M (K := K) (ι := ι))
    (H N Z : Slice (K := K) (ι := ι) (j := j))
    (hP : Pβi*Pβ=1) (hL : Lβ*Lβi=1) :
    frame (correction Pγ Pβi Lβ)
      (H-Pβ*N-receiverTop Pγ Pβ Z)
      (Lβi*(Pβ*N)-receiverBottom Lβi Pβ Z)=H-Pγ*N := by
  unfold frame
  rw [Matrix.mul_sub]
  calc
    _ = frame (correction Pγ Pβi Lβ) (H-Pβ*N) (Lβi*(Pβ*N))-
      frame (correction Pγ Pβi Lβ) (receiverTop Pγ Pβ Z)
        (receiverBottom Lβi Pβ Z) := by unfold frame; abel
    _ = _ := by rw [target Pγ Pβ Pβi Lβ Lβi H N hP hL,
      annihilation Pγ Pβ Pβi Lβ Lβi Z hP hL,sub_zero]

/-- A common right normalization leaves the normalized ratios
unchanged, using actual inverse identities, not a determinant
division in a residue field. -/
theorem right_normalization (A B Bi C Ci : M (K := K) (ι := ι))
    (hB : B*Bi=1) (hBi : Bi*B=1) (hC : C*Ci=1) (hCi : Ci*C=1) :
    (A*C)*(Ci*Bi)=A*Bi ∧ (B*C)*(Ci*Bi)=1 ∧ (Ci*Bi)*(B*C)=1 := by
  constructor
  · calc
      _ = A*((C*Ci)*Bi) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hC,Matrix.one_mul]
  constructor
  · calc
      _ = B*((C*Ci)*Bi) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hC,Matrix.one_mul,hB]
  · calc
      _ = Ci*((Bi*B)*C) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hBi,Matrix.one_mul,hCi]

end Brent.Paper2.Geometry.CommonTotalFrame
