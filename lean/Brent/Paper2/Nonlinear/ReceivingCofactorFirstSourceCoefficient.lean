import Brent.Paper2.Nonlinear.ReceivingCofactorSourcePolynomial
import Brent.Paper2.Nonlinear.RulingSourceSquareData
import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Archive.SparseExpressionTactic
import Mathlib.Data.Finset.NatAntidiagonal

/-! One original source coefficient of the first cofactor relation.
The two source degrees are extracted before the four graph parameters
are normalized by the existing exact kernel checker. -/
namespace Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourcePolynomial
open PhysicalSource SpectralCofactorSource
open RulingDeterminant DonorDivisionBoundary GraphReflection
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option Elab.async false
set_option stderrAsMessages false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- The highest s-position uses exactly the first original source-square
coefficient and the original graph denominator. The extra r² is the
retained weight in the compact cofactor transfer. -/
theorem cofactor03_source_coefficient_5_6 (b : Base K) :
    b.z*coefficient (difference b 0 3) 5 6 =
      (4*b.A*b.T*G b*b.w*(b.w+b.z)) *
        (16*b.A^4*b.T*(b.A+1)*k b) *
          ((b.T+1)*j6 b*pp b) *
            (b.A*xN b*(lvN b+F b*(b.z+1))) := by
  classical
  run_tac IO.eprintln "Expanding the compact original cofactor numerator"
  rw [difference,numerator03_single_adjugate,numerator03_single_adjugate]
  simp only [product01,adj4,SmallDet.det3,
    leftMatrix,rightMatrix,rightSource,constantMatrix,sourceTiny,sourceAdjugate,
    alternating,frame,EvenPencilFrame.leftFrame,EvenPencilFrame.rightEntries,
    EvenPencilFrame.transfer,PfaffianAdjugate.adj,PfaffianAdjugate.star,
    SkewProduct.skew,PhysicalPencilAlternatingTransfer.rowComplement,
    PhysicalPencilAlternatingTransfer.spin,PhysicalPencilAlternatingTransfer.graphDiagonal,
    ReceivingAdjugateFrame.rowGauge,SourceEvenDet.recvWeight,evenPencilDirections,
    Matrix.trace,Matrix.mul_apply,Matrix.vecMul,dotProduct,Matrix.diagonal_apply,
    Matrix.map_apply,Matrix.transpose_apply,Matrix.submatrix_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.of_apply,Fin.sum_univ_four,Fin.succAbove,Fin.castSucc,Fin.succ]
  run_tac IO.eprintln "Extracting the two original source degrees"
  simp (config := { maxSteps := 2000000 }) [coefficient,embedding,constant,sVar,rVar,
    Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_neg,
    Polynomial.coeff_C,Polynomial.coeff_X,Polynomial.coeff_one,
    Polynomial.coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_range_succ,pow_succ]
  run_tac IO.eprintln "Source coefficient extracted; checking four graph variables"
  simp [ReceivingAdjugateFrame.graphQuotient,G,G0,k,f,W,PhysicalSource.L,
    j6,pp,j5,wSquare,xN,lvN,F,hn,dn,BN,tr,det]
  all_goals sparse_ring [b.A,b.T,b.z,b.w]

end
end Brent.Paper2.Nonlinear.Receiving.ReceivingCofactorSourcePolynomial
