import Brent.Paper2.Nonlinear.ReceivingCofactorGraphData
import Brent.Paper2.Archive.SparseExpressionTactic

/-! Nine exact source evaluations of an original cofactor proportionality.
The four graph variables stay arbitrary in every certificate. The source
values reconstruct the full source family only through the separate
proved interpolation theorem. No source or graph factor is cancelled. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorGraphSamples
open PhysicalSource SpectralCofactorSource ReceivingCofactorFrame
open ReceivingCofactorSourcePolynomial ReceivingCofactorGraphData
open RulingDeterminant DonorDivisionBoundary GraphReflection
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem mixed_quadratic_sample_0 (b : Base K) :
    SourceAlternating.cgDen (sample b 0)*(sample b 0).z*numeratorDifference (sample b 0) 0 2=
      numeratorFactor (sample b 0)*(SourceAlternating.cgNum (sample b 0)*ratioDen (sample b 0)+
        (sample b 0).A*SourceAlternating.cgDen (sample b 0)*ratioNum (sample b 0)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 0: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_1 (b : Base K) :
    SourceAlternating.cgDen (sample b 1)*(sample b 1).z*numeratorDifference (sample b 1) 0 2=
      numeratorFactor (sample b 1)*(SourceAlternating.cgNum (sample b 1)*ratioDen (sample b 1)+
        (sample b 1).A*SourceAlternating.cgDen (sample b 1)*ratioNum (sample b 1)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 1: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_2 (b : Base K) :
    SourceAlternating.cgDen (sample b 2)*(sample b 2).z*numeratorDifference (sample b 2) 0 2=
      numeratorFactor (sample b 2)*(SourceAlternating.cgNum (sample b 2)*ratioDen (sample b 2)+
        (sample b 2).A*SourceAlternating.cgDen (sample b 2)*ratioNum (sample b 2)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 2: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_3 (b : Base K) :
    SourceAlternating.cgDen (sample b 3)*(sample b 3).z*numeratorDifference (sample b 3) 0 2=
      numeratorFactor (sample b 3)*(SourceAlternating.cgNum (sample b 3)*ratioDen (sample b 3)+
        (sample b 3).A*SourceAlternating.cgDen (sample b 3)*ratioNum (sample b 3)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 3: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_4 (b : Base K) :
    SourceAlternating.cgDen (sample b 4)*(sample b 4).z*numeratorDifference (sample b 4) 0 2=
      numeratorFactor (sample b 4)*(SourceAlternating.cgNum (sample b 4)*ratioDen (sample b 4)+
        (sample b 4).A*SourceAlternating.cgDen (sample b 4)*ratioNum (sample b 4)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 4: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_5 (b : Base K) :
    SourceAlternating.cgDen (sample b 5)*(sample b 5).z*numeratorDifference (sample b 5) 0 2=
      numeratorFactor (sample b 5)*(SourceAlternating.cgNum (sample b 5)*ratioDen (sample b 5)+
        (sample b 5).A*SourceAlternating.cgDen (sample b 5)*ratioNum (sample b 5)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 5: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_6 (b : Base K) :
    SourceAlternating.cgDen (sample b 6)*(sample b 6).z*numeratorDifference (sample b 6) 0 2=
      numeratorFactor (sample b 6)*(SourceAlternating.cgNum (sample b 6)*ratioDen (sample b 6)+
        (sample b 6).A*SourceAlternating.cgDen (sample b 6)*ratioNum (sample b 6)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 6: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_7 (b : Base K) :
    SourceAlternating.cgDen (sample b 7)*(sample b 7).z*numeratorDifference (sample b 7) 0 2=
      numeratorFactor (sample b 7)*(SourceAlternating.cgNum (sample b 7)*ratioDen (sample b 7)+
        (sample b 7).A*SourceAlternating.cgDen (sample b 7)*ratioNum (sample b 7)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 7: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_sample_8 (b : Base K) :
    SourceAlternating.cgDen (sample b 8)*(sample b 8).z*numeratorDifference (sample b 8) 0 2=
      numeratorFactor (sample b 8)*(SourceAlternating.cgNum (sample b 8)*ratioDen (sample b 8)+
        (sample b 8).A*SourceAlternating.cgDen (sample b 8)*ratioNum (sample b 8)) := by
  classical
  rw [numeratorDifference,numerator02_trace,numerator02_trace]
  run_tac IO.eprintln "Original cofactor 02, source evaluation 8: scalar reduction"
  simp (config := { maxSteps := 2000000 }) [sample,SourceParityInterpolation.sampleS,SourceParityInterpolation.sampleR,
      sourceBase,flip,numeratorFactor,amplitude,
      adj4,adjCoeff,minorCoeff,row,SmallDet.det3,
      leftConstant,leftLinear,rightConstant,rightLinear,
      PhysicalPencilAlternatingTransfer.leftNumerator,
      PhysicalPencilAlternatingTransfer.rightNumerator,
      PhysicalPencilAlternatingTransfer.rowComplement,
      PhysicalPencilAlternatingTransfer.spin,
      PhysicalPencilAlternatingTransfer.rightSource,
      PhysicalPencilAlternatingTransfer.graphDiagonal,
      ReceivingAdjugateFrame.rowGauge,ReceivingAdjugateFrame.graphQuotient,
      SourceEvenDet.recvWeight,SourceAlternating.rr,SourceAlternating.tiny,
      SourceAlternating.entries,EvenPencilFrame.leftFrame,EvenPencilFrame.transfer,
      evenPencilFrame,evenPencilDirections,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,
      ReceivingAdjugateFrame.divisor,sourceSquareRoot,j5,j6,j12,j13,
      pp,qq,pqPlus,pqMinus,wSquare,ratioNum,ratioDen,
      SourceAlternating.cgNum,SourceAlternating.cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,BN,tr,det,G,G0,k,f,W,PhysicalSource.L,
      Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
      Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.of_apply,Fin.sum_univ_four,Fin.sum_univ_two,
      Fin.succAbove,Fin.castSucc,Fin.succ]
  all_goals norm_num
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

theorem mixed_quadratic_samples (b : Base K) (i : Fin 9) :
    SourceAlternating.cgDen (sample b i)*(sample b i).z*numeratorDifference (sample b i) 0 2=
      numeratorFactor (sample b i)*(SourceAlternating.cgNum (sample b i)*ratioDen (sample b i)+
        (sample b i).A*SourceAlternating.cgDen (sample b i)*ratioNum (sample b i)) := by
  fin_cases i
  · exact mixed_quadratic_sample_0 b
  · exact mixed_quadratic_sample_1 b
  · exact mixed_quadratic_sample_2 b
  · exact mixed_quadratic_sample_3 b
  · exact mixed_quadratic_sample_4 b
  · exact mixed_quadratic_sample_5 b
  · exact mixed_quadratic_sample_6 b
  · exact mixed_quadratic_sample_7 b
  · exact mixed_quadratic_sample_8 b

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorGraphSamples
