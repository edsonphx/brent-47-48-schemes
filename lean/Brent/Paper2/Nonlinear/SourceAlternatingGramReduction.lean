import Brent.Paper2.Nonlinear.SourceAlternatingGraphFactorization
import Brent.Paper2.Nonlinear.SourceAlternatingProductAssembly
import Brent.Paper2.Nonlinear.ReducedSourceSquarePairing

/-! Sparse Gram decomposition of every linear combination of the original
receiving pencil. The graph coefficients remain factored throughout. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def receivingCombination (b : Base K) (x y : K) : M4 (K := K) :=
  x • SourceEvenDet.recvP b 0+y • SourceEvenDet.recvP b 1

def sourceCombination (b : Base K) (x y : K) : M4 (K := K) :=
  x • sourceMatrix b 0+y • sourceMatrix b 1

def sourceRowCombination (b : Base K) (x y : K) : M4 (K := K) :=
  x • sourceRow b 0+y • sourceRow b 1

def receiverCombinationDiagonal (b : Base K) (x y : K) : Fin 4 → K :=
  x • receiverDiagonal b 0+y • receiverDiagonal b 1

def rowCombinationDiagonal (b : Base K) (x y : K) : Fin 4 → K :=
  x • rowDiagonal b 0+y • rowDiagonal b 1

def gramColumn (b : Base K) : Fin 4 → K :=
  ![b.w*(b.w+b.z)*G b,b.w*(b.w+b.z),b.z*(b.w+b.z)*G b,b.z*b.w*G b]

def gramScalar (b : Base K) : K := b.z*b.w*(b.w+b.z)*G b

def gramDiagonal (b : Base K) (x y : K) : Fin 4 → K :=
  rowCombinationDiagonal b x y*gramColumn b*receiverCombinationDiagonal b x y

def sourceCoefficient (b : Base K) (x y : K) : K :=
  x^2*zeroCoefficient b+x*y*sumCoefficient b+y^2*squareCoefficient b

def sourceCorrection (b : Base K) (x y : K) : M4 (K := K) :=
  x^2 • zeroCorrection b+(x*y) • crossCorrection b+y^2 • squareCorrection b

private theorem diagonal_linear (x y : K) (u v : Fin 4 → K) :
    Matrix.diagonal (x • u+y • v)=x • Matrix.diagonal u+y • Matrix.diagonal v := by
  ext i j
  by_cases h : i=j <;>
    simp [Matrix.diagonal,h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]

theorem receivingCombination_factor (b : Base K) (x y : K) :
    receivingCombination b x y=
      Matrix.diagonal (SourceEvenDet.recvWeight b)*sourceCombination b x y-
        sourceFactor b • Matrix.diagonal (receiverCombinationDiagonal b x y) := by
  unfold receivingCombination sourceCombination receiverCombinationDiagonal
  rw [receiver_diagonal_factor,receiver_diagonal_factor]
  simp only [diagonal_linear,Matrix.mul_add,Matrix.mul_smul]
  module

theorem sourceCombination_core (b : Base K) (x y : K) :
    (sourceCombination b x y).transpose*core b=
      sourceFactor b • sourceRowCombination b x y := by
  simp only [sourceCombination,sourceRowCombination,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul,sourceMatrix_core]
  module

theorem core_sourceCombination (b : Base K) (x y : K) :
    core b*sourceCombination b x y=
      -(sourceFactor b • (sourceRowCombination b x y).transpose) := by
  simp only [sourceCombination,sourceRowCombination,Matrix.transpose_add,
    Matrix.transpose_smul,Matrix.mul_add,Matrix.mul_smul,core_sourceMatrix]
  module

theorem sourceRowCombination_shape (b : Base K) (x y : K) :
    sourceRowCombination b x y=shape b*Matrix.diagonal (rowCombinationDiagonal b x y) := by
  simp only [sourceRowCombination,rowCombinationDiagonal,sourceRow_shape,
    diagonal_linear,Matrix.mul_add,Matrix.mul_smul]

theorem sourceCombination_square (b : Base K) (x y : K) :
    sourceRowCombination b x y*sourceCombination b x y=
      sourceCoefficient b x y • shape b+
        (4*b.A*b.T*sourceFactor b) • sourceCorrection b x y := by
  have h00 : sourceRow b 0*sourceMatrix b 0=
      zeroCoefficient b • shape b+(4*b.A*b.T*sourceFactor b) • zeroCorrection b := by
    simpa [sourceRow,sourceMatrix] using zero_source b
  have h11 : sourceRow b 1*sourceMatrix b 1=
      squareCoefficient b • shape b+(4*b.A*b.T*sourceFactor b) • squareCorrection b := by
    simpa [sourceRow,sourceMatrix] using square_source b
  have h10 : sourceRow b 1*sourceMatrix b 0+sourceRow b 0*sourceMatrix b 1=
      sumCoefficient b • shape b+(4*b.A*b.T*sourceFactor b) • crossCorrection b := by
    simpa [sourceRow,sourceMatrix] using mixed_source b
  have hexpand : sourceRowCombination b x y*sourceCombination b x y=
      x^2 • (sourceRow b 0*sourceMatrix b 0)+
      (x*y) • (sourceRow b 1*sourceMatrix b 0+sourceRow b 0*sourceMatrix b 1)+
      y^2 • (sourceRow b 1*sourceMatrix b 1) := by
    simp only [sourceRowCombination,sourceCombination,Matrix.add_mul,
      Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul]
    module
  rw [hexpand,h00,h11,h10]
  unfold sourceCoefficient sourceCorrection
  module

theorem gram_column_factor (b : Base K) :
    Matrix.diagonal (SourceEvenDet.recvWeight b)*rr b=
      core b*Matrix.diagonal (gramColumn b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SourceEvenDet.recvWeight,rr,core,gramColumn,SkewProduct.skew,
      Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

theorem gram_row_factor (b : Base K) :
    rr b*Matrix.diagonal (SourceEvenDet.recvWeight b)=
      Matrix.diagonal (gramColumn b)*core b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SourceEvenDet.recvWeight,rr,core,gramColumn,SkewProduct.skew,
      Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

theorem gram_diagonal_factor (b : Base K) :
    Matrix.diagonal (gramColumn b)*Matrix.diagonal (SourceEvenDet.recvWeight b)=
      gramScalar b • (1 : M4 (K := K)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gramColumn,SourceEvenDet.recvWeight,gramScalar,Matrix.diagonal,
      Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring

theorem receivingCombination_pairing (b : Base K) (x y : K) :
    (receivingCombination b x y).transpose*rr b=
      sourceFactor b • (sourceRowCombination b x y*Matrix.diagonal (gramColumn b)-
        Matrix.diagonal (receiverCombinationDiagonal b x y)*rr b) := by
  rw [receivingCombination_factor,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.diagonal_transpose,Matrix.transpose_smul,Matrix.diagonal_transpose,
    Matrix.sub_mul,mul_assoc,gram_column_factor,← mul_assoc,sourceCombination_core]
  simp only [Matrix.smul_mul,smul_sub]

theorem receiving_gram_reduced (b : Base K) (x y : K) :
    gram (receivingCombination b x y) (rr b) (receivingCombination b x y)=
      sourceFactor b • (gramScalar b • (sourceRowCombination b x y*sourceCombination b x y)+
        sourceFactor b •
          (-(sourceRowCombination b x y*
                Matrix.diagonal (gramColumn b*receiverCombinationDiagonal b x y))+
            Matrix.diagonal (receiverCombinationDiagonal b x y*gramColumn b)*
                (sourceRowCombination b x y).transpose+
            Matrix.diagonal (receiverCombinationDiagonal b x y)*rr b*
                Matrix.diagonal (receiverCombinationDiagonal b x y))) := by
  have hm : (sourceRowCombination b x y*Matrix.diagonal (gramColumn b))*
        (Matrix.diagonal (SourceEvenDet.recvWeight b)*sourceCombination b x y)=
      gramScalar b • (sourceRowCombination b x y*sourceCombination b x y) := by
    calc
      _ = sourceRowCombination b x y*(Matrix.diagonal (gramColumn b)*
          Matrix.diagonal (SourceEvenDet.recvWeight b))*sourceCombination b x y := by
        simp only [mul_assoc]
      _ = _ := by
        rw [gram_diagonal_factor]
        simp only [Matrix.mul_smul,Matrix.smul_mul,mul_one]
  have hc : (Matrix.diagonal (receiverCombinationDiagonal b x y)*rr b)*
        (Matrix.diagonal (SourceEvenDet.recvWeight b)*sourceCombination b x y)=
      -(sourceFactor b •
        (Matrix.diagonal (receiverCombinationDiagonal b x y*gramColumn b)*
          (sourceRowCombination b x y).transpose)) := by
    calc
      _ = Matrix.diagonal (receiverCombinationDiagonal b x y)*
          (rr b*Matrix.diagonal (SourceEvenDet.recvWeight b))*sourceCombination b x y := by
        simp only [mul_assoc]
      _ = (Matrix.diagonal (receiverCombinationDiagonal b x y)*Matrix.diagonal (gramColumn b))*
          (core b*sourceCombination b x y) := by
        rw [gram_row_factor]
        simp only [mul_assoc]
      _ = _ := by
        rw [core_sourceCombination,Matrix.mul_neg,Matrix.mul_smul,
          Matrix.diagonal_mul_diagonal]
        rfl
  have hd : sourceRowCombination b x y*Matrix.diagonal (gramColumn b)*
      Matrix.diagonal (receiverCombinationDiagonal b x y)=
      sourceRowCombination b x y*Matrix.diagonal (gramColumn b*receiverCombinationDiagonal b x y) := by
    rw [mul_assoc,Matrix.diagonal_mul_diagonal]
    rfl
  unfold gram
  rw [receivingCombination_pairing,receivingCombination_factor,Matrix.smul_mul]
  apply congrArg (fun X : M4 (K := K) => sourceFactor b • X)
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul]
  rw [hm,hc,hd]
  module

theorem receiving_gram_formula (b : Base K) (x y : K) :
    gram (receivingCombination b x y) (rr b) (receivingCombination b x y)=
      (sourceFactor b*gramScalar b*sourceCoefficient b x y) • tiny b+
      (sourceFactor b)^2 •
        ((4*b.A*b.T*gramScalar b) • sourceCorrection b x y-
          (tiny b*Matrix.diagonal (gramDiagonal b x y)+
            Matrix.diagonal (gramDiagonal b x y)*tiny b)+
          Matrix.diagonal (receiverCombinationDiagonal b x y)*rr b*
            Matrix.diagonal (receiverCombinationDiagonal b x y)) := by
  have hs : shape b=tiny b := rfl
  have hl : sourceRowCombination b x y*
      Matrix.diagonal (gramColumn b*receiverCombinationDiagonal b x y)=
        shape b*Matrix.diagonal (gramDiagonal b x y) := by
    rw [sourceRowCombination_shape,mul_assoc,Matrix.diagonal_mul_diagonal]
    simp only [gramDiagonal,mul_assoc]
    rfl
  have hr : Matrix.diagonal (receiverCombinationDiagonal b x y*gramColumn b)*
      (sourceRowCombination b x y).transpose=
        -(Matrix.diagonal (gramDiagonal b x y)*shape b) := by
    rw [sourceRowCombination_shape,Matrix.transpose_mul,Matrix.diagonal_transpose,
      shape_transpose,Matrix.mul_neg,Matrix.mul_neg,← mul_assoc,Matrix.diagonal_mul_diagonal]
    have hd : (receiverCombinationDiagonal b x y*gramColumn b)*rowCombinationDiagonal b x y=
        gramDiagonal b x y := by
      unfold gramDiagonal
      ring
    change -(Matrix.diagonal
      ((receiverCombinationDiagonal b x y*gramColumn b)*rowCombinationDiagonal b x y)*
        shape b)=_
    rw [hd]
  rw [receiving_gram_reduced,sourceCombination_square,hl,hr,hs]
  module

end Brent.Paper2.Nonlinear.SourceAlternating
