import Brent.Paper2.Nonlinear.PfaffianCongruenceWords

/-! A determinant factor in a cofactor congruence of an alternating form.
The identities are polynomial over every commutative ring, including at
singular references. They replace two cubic adjugates by one quadratic
Pfaffian adjugate while retaining the complete determinant factor. -/
namespace Brent.Paper2.Nonlinear.PfaffianCofactorSandwich

open SkewProduct PfaffianCongruenceWords
variable {R : Type*} [CommRing R]
local notation "M" => Matrix (Fin 4) (Fin 4) R

theorem star_star (k : Fin 6 → R) :
    PfaffianAdjugate.star (PfaffianAdjugate.star k)=k := by
  funext i
  fin_cases i <;> simp [PfaffianAdjugate.star]

theorem adj_star (k : Fin 6 → R) :
    PfaffianAdjugate.adj (PfaffianAdjugate.star k)=skew k := by
  rw [PfaffianAdjugate.adj,star_star]

/-- A cofactor congruence of a skew form contains the original determinant.
No determinant is divided or assumed to be nonzero. -/
theorem cofactor_congruence (A : M) (k : Fin 6 → R) :
    A.adjugate.transpose*skew k*A.adjugate =
      A.det • padj (A*PfaffianAdjugate.adj k*A.transpose) := by
  have h := pull_left A.transpose (PfaffianAdjugate.star k)
  simp only [Matrix.transpose_transpose,adj_star,
    ← Matrix.adjugate_transpose] at h
  change A.transpose*padj (A*PfaffianAdjugate.adj k*A.transpose)=
    skew k*A.adjugate at h
  calc
    _ = A.adjugate.transpose*(A.transpose*
        padj (A*PfaffianAdjugate.adj k*A.transpose)) := by
      rw [h]
      simp only [mul_assoc]
    _ = _ := by
      rw [← mul_assoc,Matrix.adjugate_transpose,Matrix.adjugate_mul,
        Matrix.det_transpose,Matrix.smul_mul,one_mul]

theorem cofactor_congruence_transpose (A : M) (k : Fin 6 → R) :
    A.adjugate*skew k*A.adjugate.transpose =
      A.det • padj (A.transpose*PfaffianAdjugate.adj k*A) := by
  simpa only [Matrix.transpose_transpose,← Matrix.adjugate_transpose,
    Matrix.det_transpose] using cofactor_congruence A.transpose k

/-- The physical reference multiplied by its Pfaffian adjugate and
alternating row is its full Gram Pfaffian, even at a singular reference. -/
theorem reference_right_product (A : M) (o : Fin 6 → R) :
    (A*padj (A.transpose*skew o*A))*(A.transpose*skew o) =
      pf (entries (A.transpose*skew o*A)) • (1 : M) := by
  rw [pf_congruence]
  calc
    _ = A*(padj (A.transpose*skew o*A)*A.transpose*skew o) := by
      simp only [mul_assoc]
    _ = A*(pf o • A.adjugate) := by rw [pull_right]
    _ = _ := by
      simp only [Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,mul_comm]

/-- A skew insertion in the original weighted reference product has one
full Gram Pfaffian factor and a quadratic remaining reference word. -/
theorem reference_sandwich (A : M) (o k : Fin 6 → R) :
    (A*padj (A.transpose*skew o*A))*skew k*
      (padj (A.transpose*skew o*A)*A.transpose*skew o) =
    pf (entries (A.transpose*skew o*A)) •
      (PfaffianAdjugate.adj o*
        padj (A*PfaffianAdjugate.adj k*A.transpose)) := by
  rw [pull_left,pull_right,pf_congruence]
  calc
    _ = pf o • (PfaffianAdjugate.adj o*
        (A.adjugate.transpose*skew k*A.adjugate)) := by
      simp only [Matrix.mul_smul,mul_assoc]
    _ = _ := by
      rw [cofactor_congruence,Matrix.mul_smul,smul_smul,mul_comm]


/-- The Pfaffian-weighted inverse has a quadratic congruence word after
inserting an alternating form. The full Gram Pfaffian is retained. -/
theorem middle_sandwich (A : M) (o k : Fin 6 → R) :
    (padj (A.transpose*skew o*A)*A.transpose*skew o).transpose*
        skew k*(padj (A.transpose*skew o*A)*A.transpose*skew o) =
      (pf (entries (A.transpose*skew o*A))*pf o) •
        padj (A*PfaffianAdjugate.adj k*A.transpose) := by
  simp only [pull_right,Matrix.transpose_smul,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul]
  rw [cofactor_congruence,pf_congruence,smul_smul]
  congr 1
  ring

end Brent.Paper2.Nonlinear.PfaffianCofactorSandwich
