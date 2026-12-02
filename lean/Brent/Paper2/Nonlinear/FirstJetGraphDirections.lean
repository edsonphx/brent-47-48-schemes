import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Nonlinear.SourceGraphScalars
import Brent.Paper2.Archive.SparseExpressionTactic

/-! Small graph matrices controlling the cleared first-jet correction.
Both identities are polynomial in the four original graph coordinates. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetGraphDirections
open PhysicalSource SourceAlternating GraphReflection DonorDivisionBoundary
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def evenDirection (p : Base K) : M2 (K:=K) :=
  (p.z*hn p) • (1 : M2)-(2*(p.z+1)) • BN p

def oddDirection (p : Base K) : M2 (K:=K) :=
  (p.z*hn p) • (1 : M2)+(2 : K) • ON p

def evenNumerator (p : Base K) : M2 (K:=K) :=
  let d := p.A*xN p*(lvN p+F p*(p.z+1))
  !![-p.A*cgDen p*ellN p,p.A*cgDen p*d;
    cgDen p*d,-cgNum p*d-p.A*cgDen p*ellN p]

def oddNumerator (p : Base K) : M2 (K:=K) :=
  let d := p.A*xN p*(lvN p+F p*(p.z+1))
  (p.A^2*(p.z+1)^2*xN p*ellN p) • (1 : M2)+
    d • ((!![0,-p.A;1,0] : M2)*oddAN p)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem even_numerator_factor (p : Base K) :
    VN p*evenNumerator p=
      (p.A*xN p*dn p*p.z^2*F p) • evenDirection p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [VN,evenNumerator,evenDirection,cgNum,cgDen,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,tr,det,BN,PhysicalSource.L,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem odd_numerator_factor (p : Base K) :
    adj (NN p)*oddNumerator p=
      (p.A^2*xN p*dn p*lvN p*p.z^2*(p.z+1)^2) • oddDirection p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,NN,oddNumerator,oddDirection,oddAN,pN0,pN1,
      ellN,alphaN,betaN,aN,bN,xN,lvN,F,hn,dn,tr,det,BN,ON,PhysicalSource.L,W,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,Matrix.neg_apply,smul_eq_mul,Fin.sum_univ_succ] <;>
    sparse_ring [p.A,p.T,p.z,p.w]

end Brent.Paper2.Nonlinear.Receiving.FirstJetGraphDirections
