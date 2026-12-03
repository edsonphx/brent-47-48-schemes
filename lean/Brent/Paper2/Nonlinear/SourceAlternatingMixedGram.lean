import Brent.Paper2.Nonlinear.SourceAlternatingGramReduction
import Brent.Paper2.Nonlinear.SourceAlternatingMixedScalars

/-! Unconditional mixed parity of the complete original receiving pencil,
assembled from its exact sparse Gram decomposition. -/
namespace Brent.Paper2.Nonlinear.SourceAlternating
open PhysicalSource ReducedSourcePairing
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem mixed_add_left (M N P : M4 (K := K)) :
    mixed (M+N) P=mixed M P+mixed N P := by
  simp [mixed,Matrix.add_apply]
  ring

theorem mixed_sub_left (M N P : M4 (K := K)) :
    mixed (M-N) P=mixed M P-mixed N P := by
  simp [mixed,Matrix.sub_apply]
  ring

theorem mixed_smul_left (a : K) (M N : M4 (K := K)) :
    mixed (a • M) N=a*mixed M N := by
  simpa only [one_smul,mul_one] using mixed_smul a 1 M N

theorem mixed_self (M : M4 (K := K)) : mixed M M=2*pf M := by
  simp [mixed,pf,entries,SkewProduct.pf]
  ring

theorem mixed_diagonal_trace (M : M4 (K := K)) (d : Fin 4 → K) :
    mixed (M*Matrix.diagonal d+Matrix.diagonal d*M) M=
      (d 0+d 1+d 2+d 3)*pf M := by
  simp [mixed,pf,entries,SkewProduct.pf,Matrix.add_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal]
  ring

theorem tiny_pf (b : Base K) : pf (tiny (PhysicalSource.flip b))=pf (tiny b) := by
  simp [pf,entries,tiny,SkewProduct.pf,SkewProduct.skew,PhysicalSource.flip,k] <;> ring

theorem sourceFactor_flip (b : Base K) :
    sourceFactor (PhysicalSource.flip b)= -sourceFactor b := by
  simp [sourceFactor,PhysicalSource.flip]
  ring

theorem sourceCoefficient_flip (b : Base K) (x y : K) :
    sourceCoefficient (PhysicalSource.flip b) x y= -sourceCoefficient b x y := by
  simp [sourceCoefficient,zeroCoefficient,sumCoefficient,squareCoefficient,
    PhysicalSource.flip]
  ring

theorem gramScalar_flip (b : Base K) : gramScalar (PhysicalSource.flip b)=gramScalar b := rfl

theorem receiverCombinationDiagonal_flip (b : Base K) (x y : K) :
    receiverCombinationDiagonal (PhysicalSource.flip b) x y=
      receiverCombinationDiagonal b x y := rfl

theorem gramDiagonal_flip (b : Base K) (x y : K) :
    gramDiagonal (PhysicalSource.flip b) x y=gramDiagonal b x y := rfl

theorem sourceCorrection_mixed_flip (b : Base K) (x y : K) :
    mixed (sourceCorrection (PhysicalSource.flip b) x y) (tiny (PhysicalSource.flip b))=
      mixed (sourceCorrection b x y) (tiny b) := by
  have hz : mixed (zeroCorrection (PhysicalSource.flip b)) (tiny (PhysicalSource.flip b))=
      mixed (zeroCorrection b) (tiny b) := by
    simpa only [zeroCorrection] using zero_pattern_mixed_flip b
  simp only [sourceCorrection,mixed_add_left,mixed_smul_left,hz,
    squareCorrection_mixed_flip,crossCorrection_mixed_flip]

theorem receiving_mixed_formula (b : Base K) (x y : K) :
    mixed (gram (receivingCombination b x y) (rr b) (receivingCombination b x y))
        (tiny b)=
      (sourceFactor b*gramScalar b*sourceCoefficient b x y)*(2*pf (tiny b))+
      (sourceFactor b)^2*
        ((4*b.A*b.T*gramScalar b)*mixed (sourceCorrection b x y) (tiny b)-
          (gramDiagonal b x y 0+gramDiagonal b x y 1+
            gramDiagonal b x y 2+gramDiagonal b x y 3)*pf (tiny b)+
          mixed (Matrix.diagonal (receiverCombinationDiagonal b x y)*rr b*
            Matrix.diagonal (receiverCombinationDiagonal b x y)) (tiny b)) := by
  rw [receiving_gram_formula]
  have hd := mixed_diagonal_trace (tiny b) (gramDiagonal b x y)
  rw [mixed_add_left] at hd
  simp only [mixed_add_left,mixed_sub_left,mixed_smul_left,mixed_self]
  rw [hd]

theorem receiver_linear_mixed_flip (b : Base K) (x y : K) :
    mixed (gram (receivingCombination (PhysicalSource.flip b) x y)
        (rr (PhysicalSource.flip b)) (receivingCombination (PhysicalSource.flip b) x y))
      (tiny (PhysicalSource.flip b))=
    mixed (gram (receivingCombination b x y) (rr b) (receivingCombination b x y))
      (tiny b) := by
  have hd :
      mixed (Matrix.diagonal (receiverCombinationDiagonal b x y)*rr (PhysicalSource.flip b)*
          Matrix.diagonal (receiverCombinationDiagonal b x y)) (tiny (PhysicalSource.flip b))=
        mixed (Matrix.diagonal (receiverCombinationDiagonal b x y)*rr b*
          Matrix.diagonal (receiverCombinationDiagonal b x y)) (tiny b) := by
    simpa only [receiverCombinationDiagonal] using diagonal_mixed_flip_receiver_linear b x y
  have hA : (PhysicalSource.flip b).A=b.A := rfl
  have hT : (PhysicalSource.flip b).T=b.T := rfl
  rw [receiving_mixed_formula,receiving_mixed_formula]
  simp only [sourceFactor_flip,gramScalar_flip,sourceCoefficient_flip,
    gramDiagonal_flip,receiverCombinationDiagonal_flip,hA,hT,
    sourceCorrection_mixed_flip,tiny_pf,hd] <;> ring

end Brent.Paper2.Nonlinear.SourceAlternating
