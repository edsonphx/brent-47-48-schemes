import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.DonorDivisionWordData

/-! Three reduced polynomial words for the weighted donor division.
The quotient formulas are checked against the actual source in
independent entries. They are not rational inverses or sample fits. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
open PhysicalSource SourceAlternating
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem J_binding_entry (p : Base K) (i j : Fin 4) :
    (DonorPolynomial.P p 1*tinyAdj p) i j=
      srUnit p*(p.z+1)*JRed p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [JRed,srUnit,tinyAdj,entries,tiny,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,DonorPolynomial.P,
      DonorPolynomial.rowWeight,DonorPolynomial.smallH,DonorPolynomial.smallH1,
      DonorPolynomial.graphPoly,G,G0,k,W,PhysicalSource.L,
      Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L0_binding_entry (p : Base K) (i j : Fin 4) :
    ((p0 p).transpose*rd p) i j=srUnit p*p.A*p.w*L0Red p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [L0Red,p0,rd,srUnit,SourceEvenDet.recvP,SourceEvenDet.recvGraph,
      SourceEvenDet.recvWeight,DonorPolynomial.smallH,DonorPolynomial.smallH1,
      G,G0,k,f,W,PhysicalSource.L,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L1_binding_entry (p : Base K) (i j : Fin 4) :
    ((p1 p).transpose*rd p) i j=srUnit p*(p.w+p.z)*L1Red p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [L1Red,p1,rd,srUnit,SourceEvenDet.recvP,SourceEvenDet.recvGraph,
      SourceEvenDet.recvWeight,DonorPolynomial.smallH,DonorPolynomial.smallH0,
      G,G0,k,f,W,PhysicalSource.L,Matrix.mul_apply,Matrix.transpose_apply,
      Matrix.neg_apply,Fin.sum_univ_succ] <;> ring

theorem J_binding (p : Base K) :
    DonorPolynomial.P p 1*tinyAdj p=(srUnit p*(p.z+1)) • JRed p := by
  ext i j
  exact J_binding_entry p i j
theorem L0_binding (p : Base K) :
    (p0 p).transpose*rd p=(srUnit p*p.A*p.w) • L0Red p := by
  ext i j
  exact L0_binding_entry p i j
theorem L1_binding (p : Base K) :
    (p1 p).transpose*rd p=(srUnit p*(p.w+p.z)) • L1Red p := by
  ext i j
  exact L1_binding_entry p i j

end Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
