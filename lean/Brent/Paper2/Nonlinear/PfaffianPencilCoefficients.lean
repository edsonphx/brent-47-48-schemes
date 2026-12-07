import Brent.Paper2.Nonlinear.PfaffianCongruenceWords
import Mathlib.Tactic.LinearCombination

/-! Mixed coefficients of the Pfaffian pull-through identities.
The formulas are obtained inside the same affine reference pencil;
no inverse or spectral choice is used. -/
namespace Brent.Paper2.Nonlinear.PfaffianPencilCoefficients

open SkewProduct PfaffianCongruenceWords
variable {R : Type*} [Field R] [CharZero R]
local notation "M" => Matrix (Fin 4) (Fin 4) R

def cofactorLinear (A B : M) : M :=
  (2 : R)⁻¹ • ((A+B).adjugate-(A-B).adjugate-2 • B.adjugate)

def cofactorQuadratic (A B : M) : M :=
  (2 : R)⁻¹ • ((A+B).adjugate+(A-B).adjugate-2 • A.adjugate)

def gramZero (A : M) (o : Fin 6 → R) : M := A.transpose*skew o*A
def gramLinear (A B : M) (o : Fin 6 → R) : M :=
  A.transpose*skew o*B+B.transpose*skew o*A
def gramQuadratic (B : M) (o : Fin 6 → R) : M := B.transpose*skew o*B

def middleZero (A : M) (o : Fin 6 → R) : M :=
  padj (gramZero A o)*(A.transpose*skew o)
def middleLinear (A B : M) (o : Fin 6 → R) : M :=
  padj (gramZero A o)*(B.transpose*skew o)+
    padj (gramLinear A B o)*(A.transpose*skew o)
def middleQuadratic (A B : M) (o : Fin 6 → R) : M :=
  padj (gramLinear A B o)*(B.transpose*skew o)+
    padj (gramQuadratic B o)*(A.transpose*skew o)
def middleCubic (B : M) (o : Fin 6 → R) : M :=
  padj (gramQuadratic B o)*(B.transpose*skew o)

def leftZero (A : M) (o : Fin 6 → R) : M := A*padj (gramZero A o)
def leftLinear (A B : M) (o : Fin 6 → R) : M :=
  A*padj (gramLinear A B o)+B*padj (gramZero A o)
def leftQuadratic (A B : M) (o : Fin 6 → R) : M :=
  A*padj (gramQuadratic B o)+B*padj (gramLinear A B o)
def leftCubic (B : M) (o : Fin 6 → R) : M := B*padj (gramQuadratic B o)

theorem padj_affine (G H : M) (x : R) :
    padj (G+x • H)=padj G+x • padj H := by
  have he : entries (G+x • H)=fun i => entries G i+x*entries H i := by
    funext i
    fin_cases i <;>
      simp [entries,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  unfold padj
  rw [he]
  exact PfaffianAdjugate.adj_add _ _ _

theorem gram_pencil (A B : M) (o : Fin 6 → R) (x : R) :
    (A+x • B).transpose*skew o*(A+x • B)=
      gramZero A o+x • gramLinear A B o+x^2 • gramQuadratic B o := by
  simp only [gramZero,gramLinear,gramQuadratic,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul]
  module

theorem middle_pencil (A B : M) (o : Fin 6 → R) (x : R) :
    middleZero A o+x • middleLinear A B o+x^2 • middleQuadratic A B o+
      x^3 • middleCubic B o=pf o • (A+x • B).adjugate := by
  have hp := pull_right (A+x • B) o
  rw [gram_pencil,padj_affine,padj_affine] at hp
  rw [← hp]
  simp only [middleZero,middleLinear,middleQuadratic,middleCubic,
    Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,
    Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_smul,mul_assoc]
  module

theorem left_pencil (A B : M) (o : Fin 6 → R) (x : R) :
    leftZero A o+x • leftLinear A B o+x^2 • leftQuadratic A B o+
      x^3 • leftCubic B o=PfaffianAdjugate.adj o*(A+x • B).adjugate.transpose := by
  have hp := pull_left (A+x • B) o
  rw [gram_pencil,padj_affine,padj_affine] at hp
  rw [← hp]
  simp only [leftZero,leftLinear,leftQuadratic,leftCubic,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul]
  module

theorem middle_quadratic_pull (A B : M) (o : Fin 6 → R) :
    middleQuadratic A B o=pf o • cofactorQuadratic A B := by
  have hp := middle_pencil A B o 1
  have hm := middle_pencil A B o (-1)
  have hz : middleZero A o=pf o • A.adjugate := by
    simpa only [middleZero,gramZero,mul_assoc] using pull_right A o
  ext i j
  have hp' := congrArg (fun X : M => X i j) hp
  have hm' := congrArg (fun X : M => X i j) hm
  have hz' := congrArg (fun X : M => X i j) hz
  change middleZero A o i j=(pf o • A.adjugate) i j at hz'
  simp only [cofactorQuadratic,one_smul,neg_one_smul,one_pow,neg_one_sq,
    show (-1 : R)^3= -1 by ring,one_smul,neg_one_smul,← sub_eq_add_neg,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul] at hp' hm' hz' ⊢
  linear_combination (hp'+hm')/2-hz'

theorem middle_linear_pull (A B : M) (o : Fin 6 → R) :
    middleLinear A B o=pf o • cofactorLinear A B := by
  have hp := middle_pencil A B o 1
  have hm := middle_pencil A B o (-1)
  have hz : middleCubic B o=pf o • B.adjugate := by
    simpa only [middleCubic,gramQuadratic,mul_assoc] using pull_right B o
  ext i j
  have hp' := congrArg (fun X : M => X i j) hp
  have hm' := congrArg (fun X : M => X i j) hm
  have hz' := congrArg (fun X : M => X i j) hz
  change middleCubic B o i j=(pf o • B.adjugate) i j at hz'
  simp only [cofactorLinear,one_smul,neg_one_smul,one_pow,neg_one_sq,
    show (-1 : R)^3= -1 by ring,one_smul,neg_one_smul,← sub_eq_add_neg,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul] at hp' hm' hz' ⊢
  linear_combination (hp'-hm')/2-hz'

theorem left_quadratic_pull (A B : M) (o : Fin 6 → R) :
    leftQuadratic A B o=PfaffianAdjugate.adj o*(cofactorQuadratic A B).transpose := by
  have hp := left_pencil A B o 1
  have hm := left_pencil A B o (-1)
  have hz := pull_left A o
  ext i j
  have hp' := congrArg (fun X : M => X i j) hp
  have hm' := congrArg (fun X : M => X i j) hm
  have hz' := congrArg (fun X : M => X i j) hz
  change leftZero A o i j=(PfaffianAdjugate.adj o*A.adjugate.transpose) i j at hz'
  simp only [cofactorQuadratic,one_smul,neg_one_smul,one_pow,neg_one_sq,
    show (-1 : R)^3= -1 by ring,← sub_eq_add_neg,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul] at hp' hm' hz' ⊢
  linear_combination (hp'+hm')/2-hz'

theorem left_linear_pull (A B : M) (o : Fin 6 → R) :
    leftLinear A B o=PfaffianAdjugate.adj o*(cofactorLinear A B).transpose := by
  have hp := left_pencil A B o 1
  have hm := left_pencil A B o (-1)
  have hz := pull_left B o
  ext i j
  have hp' := congrArg (fun X : M => X i j) hp
  have hm' := congrArg (fun X : M => X i j) hm
  have hz' := congrArg (fun X : M => X i j) hz
  change leftCubic B o i j=(PfaffianAdjugate.adj o*B.adjugate.transpose) i j at hz'
  simp only [cofactorLinear,one_smul,neg_one_smul,one_pow,neg_one_sq,
    show (-1 : R)^3= -1 by ring,← sub_eq_add_neg,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul] at hp' hm' hz' ⊢
  linear_combination (hp'-hm')/2-hz'

end Brent.Paper2.Nonlinear.PfaffianPencilCoefficients
