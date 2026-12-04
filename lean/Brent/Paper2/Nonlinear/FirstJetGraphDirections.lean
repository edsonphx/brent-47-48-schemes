import Brent.Paper2.Nonlinear.BoundaryCorrectionPolynomials
import Brent.Paper2.Nonlinear.SourceGraphScalars
import Brent.Paper2.Archive.SparseExpressionTactic
import Mathlib.Tactic.Ring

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

/-! Use the degree-two characteristic identities of the graph matrices
instead of expanding the high-degree physical polynomials in the kernel.
The public numerators and the two factorization statements are unchanged.
Only the low-degree physical bindings below inspect A,T,z,w. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

private def qN (p : Base K) : K := lvN p+F p*(p.z+1)
private def cN (p : Base K) : K :=
  (p.A*xN p)*(-4*dn p*hn p*p.z*(p.z+1))
private def eN (p : Base K) : K := -(p.A*xN p*qN p)
private def kN (p : Base K) : K := (p.z+1)*(aN p+hn p*bN p)
private def jN (p : Base K) : K := kN p-bN p*hn p

-- These two identities use only the four entries of an abstract matrix.
private theorem mul_linear (M : M2 (K:=K)) (a b c e : K) :
    (a • (1 : M2 (K:=K))+b • M)*(c • (1 : M2 (K:=K))+e • M)=
      (a*c-b*e*det M) • (1 : M2 (K:=K))+
      (a*e+b*c+b*e*tr M) • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [det,tr,Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

private theorem adj_sub_linear (M : M2 (K:=K)) (a b : K) :
    adj (a • (1 : M2 (K:=K))-b • M)=
      (a-b*tr M) • (1 : M2 (K:=K))+b • M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj,tr,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      Matrix.one_apply,smul_eq_mul] <;> ring

-- Low-degree bindings; the trace and determinant are never expanded in the
-- high-degree scalar identities.
private theorem cgDen_eq (p : Base K) : cgDen p = -xN p := by
  simp [cgDen,xN,BN] <;> ring

private theorem cgNum_eq (p : Base K) : cgNum p = BN p 1 1-BN p 0 0 := by
  simp [cgNum,BN,PhysicalSource.L] <;> ring

private theorem bn01_eq (p : Base K) : BN p 0 1 = p.A*xN p := by
  simp [BN,xN] <;> ring

private theorem bn10_eq (p : Base K) : BN p 1 0 = xN p := rfl

private theorem on01_eq (p : Base K) : ON p 0 1 = p.A*ON p 1 0 := by
  simp [ON] <;> ring

private theorem odd_trace_binding (p : Base K) : tr (ON p)=hn p := by
  simp [tr,ON,hn,BN,PhysicalSource.L] <;> ring

private theorem odd_det_binding (p : Base K) :
    det (ON p)=(p.z+1)^2*dn p := by
  simp [det,ON,dn,BN,PhysicalSource.L] <;> ring

private theorem pN0_eq (p : Base K) :
    pN0 p=(p.z+1)^2*BN p 0 0-ON p 0 0 := by
  simp [pN0,BN,ON,PhysicalSource.L,W] <;> ring

private theorem ell_combine (p : Base K) :
    ellN p+qN p*BN p 0 0 = -4*dn p*hn p*p.z*(p.z+1) := by
  have hd : BN p 1 1 = hn p-BN p 0 0 := by
    unfold hn tr
    ring
  simp only [ellN,alphaN,betaN,aN,bN,qN,lvN,F,hd]
  ring

private theorem cN_eq (p : Base K) :
    cN p=p.A*xN p*ellN p+(p.A*xN p*qN p)*BN p 0 0 := by
  unfold cN
  rw [← ell_combine]
  ring

private theorem even_num_linear (p : Base K) :
    evenNumerator p=cN p • (1 : M2 (K:=K))+eN p • BN p := by
  rw [cN_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evenNumerator,cgDen_eq,cgNum_eq,bn01_eq,bn10_eq,eN,qN,
      Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul] <;> ring

private theorem odd_num_linear (p : Base K) :
    oddNumerator p=(p.A*(p.z+1)^2*cN p) • (1 : M2 (K:=K))+
      (p.A*eN p) • ON p := by
  rw [cN_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddNumerator,oddAN,pN1,pN0_eq,on01_eq,eN,qN,
      Matrix.mul_apply,Matrix.add_apply,Matrix.smul_apply,
      Matrix.one_apply,Fin.sum_univ_two,smul_eq_mul] <;> ring

private theorem vn_linear (p : Base K) :
    VN p=aN p • (1 : M2 (K:=K))+bN p • BN p := rfl

private theorem nn_linear (p : Base K) :
    NN p=kN p • (1 : M2 (K:=K))-bN p • ON p := by
  ext i j
  simp only [NN,kN,aN,bN,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

private theorem adj_nn_linear (p : Base K) :
    adj (NN p)=jN p • (1 : M2 (K:=K))+bN p • ON p := by
  simp only [nn_linear,adj_sub_linear,odd_trace_binding,jN]

-- Four scalar polynomial checks in the abstract invariants. No physical
-- entries or reflected sparse syntax trees are expanded here.
private theorem even_scalar_one (p : Base K) :
    aN p*cN p-bN p*eN p*dn p =
      (p.A*xN p*dn p*p.z^2*F p)*(p.z*hn p) := by
  simp only [aN,bN,cN,eN,qN,lvN,F]
  ring

private theorem even_scalar_graph (p : Base K) :
    aN p*eN p+bN p*cN p+bN p*eN p*hn p =
      -(p.A*xN p*dn p*p.z^2*F p)*(2*(p.z+1)) := by
  simp only [aN,bN,cN,eN,qN,lvN,F]
  ring

private theorem odd_scalar_one (p : Base K) :
    jN p*(p.A*(p.z+1)^2*cN p)-bN p*(p.A*eN p)*((p.z+1)^2*dn p) =
      (p.A^2*xN p*dn p*lvN p*p.z^2*(p.z+1)^2)*(p.z*hn p) := by
  simp only [jN,kN,aN,bN,cN,eN,qN,lvN,F]
  ring

private theorem odd_scalar_graph (p : Base K) :
    jN p*(p.A*eN p)+bN p*(p.A*(p.z+1)^2*cN p)+bN p*(p.A*eN p)*hn p =
      (p.A^2*xN p*dn p*lvN p*p.z^2*(p.z+1)^2)*2 := by
  simp only [jN,kN,aN,bN,cN,eN,qN,lvN,F]
  ring

theorem even_numerator_factor (p : Base K) :
    VN p*evenNumerator p=
      (p.A*xN p*dn p*p.z^2*F p) • evenDirection p := by
  rw [vn_linear,even_num_linear,mul_linear]
  change (aN p*cN p-bN p*eN p*dn p) • (1 : M2 (K:=K))+
    (aN p*eN p+bN p*cN p+bN p*eN p*hn p) • BN p = _
  rw [even_scalar_one,even_scalar_graph]
  ext i j
  simp only [evenDirection,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul]
  ring

theorem odd_numerator_factor (p : Base K) :
    adj (NN p)*oddNumerator p=
      (p.A^2*xN p*dn p*lvN p*p.z^2*(p.z+1)^2) • oddDirection p := by
  rw [adj_nn_linear,odd_num_linear,mul_linear,odd_trace_binding,odd_det_binding,
    odd_scalar_one,odd_scalar_graph]
  ext i j
  simp only [oddDirection,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end Brent.Paper2.Nonlinear.Receiving.FirstJetGraphDirections
