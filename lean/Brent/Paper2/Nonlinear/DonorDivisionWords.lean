import Brent.Paper2.Nonlinear.EtaDivisionData
import Brent.Paper2.Nonlinear.SourceAffineBinding
import Brent.Paper2.Nonlinear.DonorDivisionWordData
import Brent.Paper2.Nonlinear.SourceAlternatingProductAssembly

/-! Three reduced polynomial words for the weighted donor division.
The quotient formulas are checked against the actual source in
independent entries. They are not rational inverses or sample fits. -/
namespace Brent.Paper2.Nonlinear.Receiving.DonorDivisionWords
open PhysicalSource SourceAlternating
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]

/-- The exact source-only contraction with the original Pfaffian
adjugate has six nonzero entries after extracting the common source
factor. No graph variables or nonvanishing hypotheses enter it. -/
def adjugateSourceCore (p : Base K) : M4 (K:=K) :=
  let A := p.A; let T := p.T; let s := p.s; let r := p.r
  !![0,0,4*A*T*r*(r+1),0;
    0,0,4*A*T*r*(s-1),0;
    4*A*T*r*(A-T)*(r+1),4*A*T*r*(T+1)*(s-1),0,0;
    -4*A*T*r*(A-T)*(s-1),4*A*T*s*(T+1)*(r+1),0,0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem smallH1_tinyAdj_factor (p : Base K) :
    DonorPolynomial.smallH1 p*tinyAdj p=
      srUnit p • adjugateSourceCore p := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.smallH1,tinyAdj,entries,tiny,
      PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,
      srUnit,adjugateSourceCore,k,Matrix.mul_apply,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_succ] <;> ring

/-- Only the diagonal graph correction and the sparse source
contraction remain in the reduced donor word. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem J_graph_entry (p : Base K) (i j : Fin 4) :
    DonorPolynomial.rowWeight p i*adjugateSourceCore p i j-
      donorDiagonal p 1 i*tinyAdj p i j=(p.z+1)*JRed p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [DonorPolynomial.rowWeight,adjugateSourceCore,donorDiagonal,
      tinyAdj,entries,tiny,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,JRed,G,G0,k,W,PhysicalSource.L] <;> ring

/-- Reuse the exact contracted receiving row. The common source
factor is already extracted by receiving_pairing_factor. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L0_graph_entry (p : Base K) (i j : Fin 4) :
    sourceRow p 1 i j*pairingColumn p j-
      receiverDiagonal p 1 i*rd p i j=p.w*L0Red p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [sourceRow,ReducedSourcePairing.row1,pairingColumn,
      receiverDiagonal,rd,L0Red,G,G0,k,f,W,PhysicalSource.L] <;> ring

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem L1_graph_entry (p : Base K) (i j : Fin 4) :
    -(sourceRow p 0 i j*pairingColumn p j-
      receiverDiagonal p 0 i*rd p i j)=(p.w+p.z)*L1Red p i j := by
  fin_cases i <;> fin_cases j <;>
    simp [sourceRow,ReducedSourcePairing.row0,pairingColumn,
      receiverDiagonal,rd,L1Red,G,G0,k,f,W,PhysicalSource.L] <;> ring

theorem J_binding_entry (p : Base K) (i j : Fin 4) :
    (DonorPolynomial.P p 1*tinyAdj p) i j=
      srUnit p*(p.z+1)*JRed p i j := by
  have hp := donor_diagonal_factor p (1 : Fin 2)
  change DonorPolynomial.P p 1=
    Matrix.diagonal (DonorPolynomial.rowWeight p)*DonorPolynomial.smallH1 p-
      srUnit p • Matrix.diagonal (donorDiagonal p 1) at hp
  calc
    _ = srUnit p*(DonorPolynomial.rowWeight p i*adjugateSourceCore p i j-
        donorDiagonal p 1 i*tinyAdj p i j) := by
      rw [hp,Matrix.sub_mul,mul_assoc,smallH1_tinyAdj_factor,
        Matrix.mul_smul,Matrix.smul_mul]
      simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.diagonal_mul,smul_eq_mul]
      ring
    _ = _ := by rw [J_graph_entry] <;> ring

theorem L0_binding_entry (p : Base K) (i j : Fin 4) :
    ((p0 p).transpose*rd p) i j=srUnit p*p.A*p.w*L0Red p i j := by
  calc
    _ = p.A*srUnit p*(sourceRow p 1 i j*pairingColumn p j-
        receiverDiagonal p 1 i*rd p i j) := by
      rw [p0,Matrix.transpose_smul,Matrix.smul_mul,receiving_pairing_factor]
      simp only [Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_diagonal,
        Matrix.diagonal_mul,smul_eq_mul,ReducedSourcePairing.sourceFactor,srUnit]
      ring
    _ = _ := by rw [L0_graph_entry] <;> ring

theorem L1_binding_entry (p : Base K) (i j : Fin 4) :
    ((p1 p).transpose*rd p) i j=srUnit p*(p.w+p.z)*L1Red p i j := by
  calc
    _ = srUnit p*(-(sourceRow p 0 i j*pairingColumn p j-
        receiverDiagonal p 0 i*rd p i j)) := by
      rw [p1,Matrix.transpose_neg,Matrix.neg_mul,receiving_pairing_factor]
      simp only [Matrix.neg_apply,Matrix.smul_apply,Matrix.sub_apply,
        Matrix.mul_diagonal,Matrix.diagonal_mul,smul_eq_mul,
        ReducedSourcePairing.sourceFactor,srUnit]
      ring
    _ = _ := by rw [L1_graph_entry] <;> ring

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
