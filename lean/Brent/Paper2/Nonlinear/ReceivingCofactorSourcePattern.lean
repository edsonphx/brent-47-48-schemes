import Brent.Paper2.Nonlinear.ReceivingCofactorSourcePolynomial
import Brent.Paper2.Nonlinear.SourceCofactorPattern
import Mathlib.Data.Finset.NatAntidiagonal

/-! Bind each of the three original compact cofactor words to the common
source pattern. Only matrix-entry coefficients of source degree at most
two in s and three in r are extracted; no full cofactor coefficient is
expanded to establish the support. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourcePattern
open PhysicalSource SpectralCofactorSource ReceivingCofactorSourcePolynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def entryRow : Fin 52 → Fin 4 := ![0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3]
private def entryCol : Fin 52 → Fin 4 := ![0,0,0,0,0,1,1,1,1,2,2,3,3,0,0,0,0,1,1,1,1,1,2,2,3,3,0,0,1,1,2,2,2,2,2,3,3,3,3,0,0,1,1,2,2,2,2,3,3,3,3,3]
private def entryS : Fin 52 → Nat := ![0,1,1,1,2,1,1,2,2,1,2,2,2,0,0,1,1,0,1,1,1,2,1,1,1,2,0,1,1,1,0,1,1,1,2,1,1,2,2,0,0,0,1,0,0,1,1,0,1,1,1,2]
private def entryR : Fin 52 → Nat := ![2,1,2,3,2,1,2,1,2,2,2,1,2,2,3,2,3,2,1,2,3,2,2,3,2,2,2,2,1,2,2,1,2,3,2,1,2,1,2,2,3,2,2,2,3,2,3,2,1,2,3,2]

private def coordinate (P : MatrixPolynomial (K := K)) (i : Fin 52) : K :=
  ReceivingCofactorSourcePolynomial.coefficient (P (entryRow i) (entryCol i))
    (entryS i) (entryR i)

def data00 (b : Base K) : Fin 52 → K := coordinate (product00 b sVar rVar)
def data01 (b : Base K) : Fin 52 → K := coordinate (product01 b sVar rVar)
def data11 (b : Base K) : Fin 52 → K := coordinate (product11 b sVar rVar)

theorem product00_reconstruction (b : Base K) (s r : Bivariate (K := K)) :
    product00 b s r=
      SourceCofactorPattern.matrix (fun i => constant (data00 b i)) s r := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp (config := { maxSteps := 1000000 }) [product00,data00,SourceCofactorPattern.matrix,coordinate,entryRow,entryCol,entryS,entryR,
      ReceivingCofactorSourcePolynomial.coefficient,leftMatrix,rightMatrix,rightSource,
      constantMatrix,sourceTiny,sourceAdjugate,alternating,frame,
      EvenPencilFrame.leftFrame,EvenPencilFrame.rightEntries,EvenPencilFrame.transfer,
      PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,SourceEvenDet.recvWeight,evenPencilDirections,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,
      embedding,constant,sVar,rVar,k,
      Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_neg,
      Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_one,
      Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ,
      map_add,map_sub,map_mul,map_neg,map_pow,pow_succ] <;> ring

theorem product01_reconstruction (b : Base K) (s r : Bivariate (K := K)) :
    product01 b s r=
      SourceCofactorPattern.matrix (fun i => constant (data01 b i)) s r := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp (config := { maxSteps := 1000000 }) [product01,data01,SourceCofactorPattern.matrix,coordinate,entryRow,entryCol,entryS,entryR,
      ReceivingCofactorSourcePolynomial.coefficient,leftMatrix,rightMatrix,rightSource,
      constantMatrix,sourceTiny,sourceAdjugate,alternating,frame,
      EvenPencilFrame.leftFrame,EvenPencilFrame.rightEntries,EvenPencilFrame.transfer,
      PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,SourceEvenDet.recvWeight,evenPencilDirections,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,
      embedding,constant,sVar,rVar,k,
      Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_neg,
      Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_one,
      Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ,
      map_add,map_sub,map_mul,map_neg,map_pow,pow_succ] <;> ring

theorem product11_reconstruction (b : Base K) (s r : Bivariate (K := K)) :
    product11 b s r=
      SourceCofactorPattern.matrix (fun i => constant (data11 b i)) s r := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals
    simp (config := { maxSteps := 1000000 }) [product11,data11,SourceCofactorPattern.matrix,coordinate,entryRow,entryCol,entryS,entryR,
      ReceivingCofactorSourcePolynomial.coefficient,leftMatrix,rightMatrix,rightSource,
      constantMatrix,sourceTiny,sourceAdjugate,alternating,frame,
      EvenPencilFrame.leftFrame,EvenPencilFrame.rightEntries,EvenPencilFrame.transfer,
      PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,SourceEvenDet.recvWeight,evenPencilDirections,
      Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,
      embedding,constant,sVar,rVar,k,
      Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_neg,
      Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_one,
      Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ,
      map_add,map_sub,map_mul,map_neg,map_pow,pow_succ] <;> ring

private theorem evaluation_pattern (c : Fin 52 → K)
    (s r : Bivariate (K := K)) (x y : K) :
    (SourceCofactorPattern.matrix (fun i => constant (c i)) s r).map (evaluation x y)=
      SourceCofactorPattern.matrix c (evaluation x y s) (evaluation x y r) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SourceCofactorPattern.matrix,Matrix.map_apply,map_add,map_mul,map_pow]

theorem original_product00 (b : Base K) :
    ReceivingCofactorFrame.leftConstant b*(ReceivingCofactorFrame.rightConstant b).transpose=
      SourceCofactorPattern.matrix (data00 b) b.s b.r := by
  have h := congrArg (fun M : MatrixPolynomial (K := K) => M.map (evaluation b.s b.r))
    (product00_reconstruction b sVar rVar)
  have ht (M : MatrixPolynomial (K := K)) :
      M.transpose.map (evaluation b.s b.r)=(M.map (evaluation b.s b.r)).transpose := rfl
  rw [product00,Matrix.map_mul,ht,evaluation_leftMatrix,evaluation_rightMatrix,
    evaluation_pattern] at h
  simp only [evaluation_sVar,evaluation_rVar] at h
  exact h

theorem original_product01 (b : Base K) :
    ReceivingCofactorFrame.leftConstant b*(ReceivingCofactorFrame.rightLinear b).transpose=
      SourceCofactorPattern.matrix (data01 b) b.s b.r := by
  have h := congrArg (fun M : MatrixPolynomial (K := K) => M.map (evaluation b.s b.r))
    (product01_reconstruction b sVar rVar)
  have ht (M : MatrixPolynomial (K := K)) :
      M.transpose.map (evaluation b.s b.r)=(M.map (evaluation b.s b.r)).transpose := rfl
  rw [product01,Matrix.map_mul,ht,evaluation_leftMatrix,evaluation_rightMatrix,
    evaluation_pattern] at h
  simp only [evaluation_sVar,evaluation_rVar] at h
  exact h

theorem original_product11 (b : Base K) :
    ReceivingCofactorFrame.leftLinear b*(ReceivingCofactorFrame.rightLinear b).transpose=
      SourceCofactorPattern.matrix (data11 b) b.s b.r := by
  have h := congrArg (fun M : MatrixPolynomial (K := K) => M.map (evaluation b.s b.r))
    (product11_reconstruction b sVar rVar)
  have ht (M : MatrixPolynomial (K := K)) :
      M.transpose.map (evaluation b.s b.r)=(M.map (evaluation b.s b.r)).transpose := rfl
  rw [product11,Matrix.map_mul,ht,evaluation_leftMatrix,evaluation_rightMatrix,
    evaluation_pattern] at h
  simp only [evaluation_sVar,evaluation_rVar] at h
  exact h

theorem data00_flip (b : Base K) : data00 (flip b)=data00 b := rfl
theorem data01_flip (b : Base K) : data01 (flip b)=data01 b := rfl
theorem data11_flip (b : Base K) : data11 (flip b)=data11 b := rfl

theorem numerator03_pattern (b : Base K) :
    ReceivingCofactorFrame.numeratorCoefficient b 0 3=
      Matrix.trace (adj4 (SourceCofactorPattern.matrix (data01 b) b.s b.r)) := by
  rw [ReceivingCofactorFrame.numeratorCoefficient,
    AdjugateCoefficientTrace.coefficient_zero,AdjugateCoefficientTrace.coefficient_three,
    AdjugateCoefficientTrace.adjugate_product,original_product01]

theorem numerator13_pattern (b : Base K) :
    ReceivingCofactorFrame.numeratorCoefficient b 1 3=
      Matrix.trace (adjCoeff
        (SourceCofactorPattern.matrix (data01 b) b.s b.r)
        (SourceCofactorPattern.matrix (data11 b) b.s b.r) 1) := by
  rw [ReceivingCofactorFrame.numeratorCoefficient,
    AdjugateCoefficientTrace.coefficient_three,AdjugateCoefficientTrace.fixed_right,
    original_product01,original_product11]

theorem numerator02_pattern (b : Base K) :
    ReceivingCofactorFrame.numeratorCoefficient b 0 2=
      Matrix.trace (adjCoeff
        (SourceCofactorPattern.matrix (data00 b) b.s b.r)
        (SourceCofactorPattern.matrix (data01 b) b.s b.r) 2) := by
  rw [ReceivingCofactorFrame.numeratorCoefficient,
    AdjugateCoefficientTrace.coefficient_zero,AdjugateCoefficientTrace.fixed_left,
    original_product00,original_product01]

/-- The first original parity coefficient has the complete nine-position
source reconstruction with no degree or support hypothesis. -/
theorem difference03_expansion (b : Base K) :
    ReceivingCofactorFrame.numeratorDifference b 0 3=
      SourceParityInterpolation.value (SourceCofactorPattern.coefficient (data01 b))
        b.s b.r := by
  rw [ReceivingCofactorFrame.numeratorDifference,numerator03_pattern,
    numerator03_pattern,data01_flip]
  exact SourceCofactorPattern.parity_expansion (data01 b) b.s b.r

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourcePattern
