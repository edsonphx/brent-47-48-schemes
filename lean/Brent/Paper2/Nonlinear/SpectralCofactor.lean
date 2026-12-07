import Brent.Paper2.Nonlinear.SpectralGauge
import Brent.Paper2.Nonlinear.PhysicalCofactorClosure
import Brent.Paper2.Nonlinear.FixedRulingPolarization

/-! Denominator-cleared source identities for the two-root spectral
cofactor. The variables of PhysicalSource.Base remain independent.
No numerical or modular specialization enters either proof. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactor
open PhysicalSource CubicBalance SourceAlternating
open SpectralCofactorSource SpectralGauge
open RulingDeterminant
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared_c (p : Base K) :
    ratioDen p*rawCoeff p 1 3=ratioNum p*rawCoeff p 0 3 := by
  simp [rawCoeff,rawForm,rawAdj,adjCoeff,minorCoeff,row,cofactorForm,
      padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      rr,tiny,SkewProduct.skew,p0,p1,
      SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      SmallDet.det3,PhysicalSource.flip,k,G,G0,f,W,PhysicalSource.L,
      ratioNum,ratioDen,DonorDivisionBoundary.ellN,
      DonorDivisionBoundary.alphaN,DonorDivisionBoundary.betaN,
      DonorDivisionBoundary.aN,DonorDivisionBoundary.bN,DonorDivisionBoundary.xN,
      GraphReflection.lvN,GraphReflection.F,GraphReflection.hn,
      GraphReflection.dn,GraphReflection.BN,tr,det,
      cgNum,cgDen,Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.neg_apply,Matrix.sub_apply,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ,smul_eq_mul]
  ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cleared_a (p : Base K) :
    cgDen p*ratioDen p*rawCoeff p 0 2=
      (cgNum p*ratioDen p+p.A*cgDen p*ratioNum p)*rawCoeff p 0 3 := by
  simp [rawCoeff,rawForm,rawAdj,adjCoeff,minorCoeff,row,cofactorForm,
      padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      rr,tiny,SkewProduct.skew,p0,p1,
      SourceEvenDet.recvP,SourceEvenDet.recvWeight,SourceEvenDet.recvGraph,
      DonorPolynomial.smallH,DonorPolynomial.smallH0,DonorPolynomial.smallH1,
      SmallDet.det3,PhysicalSource.flip,k,G,G0,f,W,PhysicalSource.L,
      ratioNum,ratioDen,DonorDivisionBoundary.ellN,
      DonorDivisionBoundary.alphaN,DonorDivisionBoundary.betaN,
      DonorDivisionBoundary.aN,DonorDivisionBoundary.bN,DonorDivisionBoundary.xN,
      GraphReflection.lvN,GraphReflection.F,GraphReflection.hn,
      GraphReflection.dn,GraphReflection.BN,tr,det,
      cgNum,cgDen,Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,Matrix.neg_apply,Matrix.sub_apply,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ,smul_eq_mul]
  ring


end Brent.Paper2.Nonlinear.Receiving.SpectralCofactor
