import Brent.Paper2.Nonlinear.SourceAlternatingGraphData
import Mathlib.Tactic.Module

namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource
open ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

def sourceMatrix (b : Base K) (h : Fin 2) : M4 (K := K) :=
  if h=0 then DonorPolynomial.smallH0 b else DonorPolynomial.smallH1 b

theorem sourceMatrix_core (b : Base K) (h : Fin 2) :
    (sourceMatrix b h).transpose*core b=sourceFactor b • sourceRow b h := by
  fin_cases h
  · simpa [sourceMatrix,sourceRow] using smallH0_transpose_core b
  · simpa [sourceMatrix,sourceRow] using smallH1_transpose_core b

theorem core_sourceMatrix (b : Base K) (h : Fin 2) :
    core b*sourceMatrix b h= -(sourceFactor b • (sourceRow b h).transpose) := by
  have hc : (core b).transpose= -core b := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [core,SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply]
  have ht := congrArg Matrix.transpose (sourceMatrix_core b h)
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,hc,Matrix.neg_mul,
    Matrix.transpose_smul] at ht
  exact neg_eq_iff_eq_neg.mp ht

theorem receiver_diagonal_factor (b : Base K) (h : Fin 2) :
    SourceEvenDet.recvP b h=
      Matrix.diagonal (SourceEvenDet.recvWeight b)*sourceMatrix b h-
        sourceFactor b • Matrix.diagonal (receiverDiagonal b h) := by
  ext i j
  simp only [SourceEvenDet.recvP,Matrix.diagonal_mul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [SourceEvenDet.recvGraph,sourceMatrix,
      DonorPolynomial.smallH,receiverDiagonal,sourceFactor,
      Matrix.diagonal,Matrix.of_apply] <;> ring

theorem donor_diagonal_factor (b : Base K) (h : Fin 2) :
    DonorPolynomial.P b (Fin.castLE (by decide) h)=
      Matrix.diagonal (DonorPolynomial.rowWeight b)*sourceMatrix b h-
        sourceFactor b • Matrix.diagonal (donorDiagonal b h) := by
  ext i j
  simp only [DonorPolynomial.P,Matrix.diagonal_mul,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.graphPoly,sourceMatrix,
      DonorPolynomial.smallH,donorDiagonal,sourceFactor,
      Matrix.diagonal,Matrix.of_apply] <;> ring

theorem pairing_column_factor (b : Base K) :
    Matrix.diagonal (SourceEvenDet.recvWeight b)*rd b=
      core b*Matrix.diagonal (pairingColumn b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SourceEvenDet.recvWeight,rd,core,pairingColumn,SkewProduct.skew,
      Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

theorem pairing_row_factor (b : Base K) :
    rd b*Matrix.diagonal (DonorPolynomial.rowWeight b)=
      Matrix.diagonal (pairingRow b)*core b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.rowWeight,rd,core,pairingRow,SkewProduct.skew,
      Matrix.diagonal_mul,Matrix.mul_diagonal] <;> ring

theorem pairing_diagonal_factor (b : Base K) :
    Matrix.diagonal (pairingColumn b)*Matrix.diagonal (DonorPolynomial.rowWeight b)=
      pairingScalar b • (1 : M4 (K := K)) := by
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairingColumn,DonorPolynomial.rowWeight,pairingScalar,
      Matrix.diagonal,Matrix.of_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul] <;> ring

theorem receiving_pairing_factor (b : Base K) (h : Fin 2) :
    (SourceEvenDet.recvP b h).transpose*rd b=
      sourceFactor b • (sourceRow b h*Matrix.diagonal (pairingColumn b)-
        Matrix.diagonal (receiverDiagonal b h)*rd b) := by
  rw [receiver_diagonal_factor,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.diagonal_transpose,Matrix.transpose_smul,Matrix.diagonal_transpose,
    Matrix.sub_mul,mul_assoc,pairing_column_factor,← mul_assoc,sourceMatrix_core]
  simp only [Matrix.smul_mul,smul_sub]

theorem reduced_pairing (b : Base K) (h k : Fin 2) :
    (SourceEvenDet.recvP b h).transpose*rd b*
        DonorPolynomial.P b (Fin.castLE (by decide) k)=
      sourceFactor b • (pairingScalar b • (sourceRow b h*sourceMatrix b k)+
        sourceFactor b • graphTerm b h k) := by
  have hm : (sourceRow b h*Matrix.diagonal (pairingColumn b))*
        (Matrix.diagonal (DonorPolynomial.rowWeight b)*sourceMatrix b k)=
      pairingScalar b • (sourceRow b h*sourceMatrix b k) := by
    calc
      _ = sourceRow b h*(Matrix.diagonal (pairingColumn b)*
          Matrix.diagonal (DonorPolynomial.rowWeight b))*sourceMatrix b k := by
        simp only [mul_assoc]
      _ = _ := by
        rw [pairing_diagonal_factor]
        simp only [Matrix.mul_smul,Matrix.smul_mul,mul_one]
  have hc : (Matrix.diagonal (receiverDiagonal b h)*rd b)*
        (Matrix.diagonal (DonorPolynomial.rowWeight b)*sourceMatrix b k)=
      -(sourceFactor b •
        (Matrix.diagonal (receiverDiagonal b h*pairingRow b)*
          (sourceRow b k).transpose)) := by
    calc
      _ = Matrix.diagonal (receiverDiagonal b h)*
          (rd b*Matrix.diagonal (DonorPolynomial.rowWeight b))*sourceMatrix b k := by
        simp only [mul_assoc]
      _ = (Matrix.diagonal (receiverDiagonal b h)*Matrix.diagonal (pairingRow b))*
          (core b*sourceMatrix b k) := by
        rw [pairing_row_factor]
        simp only [mul_assoc]
      _ = _ := by
        rw [core_sourceMatrix,Matrix.mul_neg,Matrix.mul_smul,
          Matrix.diagonal_mul_diagonal]
        rfl
  have hd : sourceRow b h*Matrix.diagonal (pairingColumn b)*
      Matrix.diagonal (donorDiagonal b k)=
      sourceRow b h*Matrix.diagonal (pairingColumn b*donorDiagonal b k) := by
    rw [mul_assoc,Matrix.diagonal_mul_diagonal]
    rfl
  rw [receiving_pairing_factor,donor_diagonal_factor,Matrix.smul_mul]
  apply congrArg (fun X : M4 (K := K) => sourceFactor b • X)
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul]
  rw [hm,hc,hd]
  unfold graphTerm
  module

def polynomialScale (b : Base K) : K :=
  b.A*sourceFactor b*pairingScalar b*
    (cgDen b*sumCoefficient b-cgNum b*squareCoefficient b+
      sourceFactor b*graphScalar b)

theorem weighted_reduced (b : Base K) :
    zNumer b=
      (b.A*sourceFactor b*pairingScalar b*
        (cgDen b*sumCoefficient b-cgNum b*squareCoefficient b)) • shape b+
      (b.A*(sourceFactor b)^2) • weightedGraph b := by
  have hz : zNumer b=b.A •
      (cgDen b • ((SourceEvenDet.recvP b 1).transpose*rd b*DonorPolynomial.P b 0)-
       cgNum b • ((SourceEvenDet.recvP b 1).transpose*rd b*DonorPolynomial.P b 1)+
       cgDen b • ((SourceEvenDet.recvP b 0).transpose*rd b*DonorPolynomial.P b 1)) := by
    simp only [zNumer,p0,p1,gram,Matrix.transpose_smul,Matrix.transpose_neg,
      Matrix.smul_mul,Matrix.neg_mul]
    module
  have hp10 := reduced_pairing b 1 0
  have hp11 := reduced_pairing b 1 1
  have hp01 := reduced_pairing b 0 1
  have hc0 : (Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) : Fin 4)=0 := by decide +kernel
  have hc1 : (Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) : Fin 4)=1 := by decide +kernel
  rw [hc0] at hp10
  rw [hc1] at hp11 hp01
  have hm : sourceRow b 1*sourceMatrix b 0+sourceRow b 0*sourceMatrix b 1=
      sumCoefficient b • shape b+
        (4*b.A*b.T*sourceFactor b) • crossCorrection b := by
    simpa [sourceRow,sourceMatrix] using mixed_source b
  have hs : sourceRow b 1*sourceMatrix b 1=
      squareCoefficient b • shape b+
        (4*b.A*b.T*sourceFactor b) • squareCorrection b := by
    simpa [sourceRow,sourceMatrix] using square_source b
  have hmr : sourceRow b 0*sourceMatrix b 1=
      sumCoefficient b • shape b+
        (4*b.A*b.T*sourceFactor b) • crossCorrection b-
          sourceRow b 1*sourceMatrix b 0 := by
    calc
      _ = (sourceRow b 1*sourceMatrix b 0+sourceRow b 0*sourceMatrix b 1)-
          sourceRow b 1*sourceMatrix b 0 := by abel
      _ = _ := by rw [hm]
  rw [hz,hp10,hp11,hp01]
  rw [hs,hmr]
  unfold weightedGraph
  module

end Brent.Paper2.Nonlinear.SourceAlternating
