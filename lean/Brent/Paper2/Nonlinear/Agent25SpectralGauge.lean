import Brent.Paper2.Nonlinear.SpectralCofactorTraceBinding

/-! Remove the physical row/column gauges before computing the two
spectral cofactor coefficients. All identities below are polynomial
matrix identities; no cancellation by a cofactor or determinant is used. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent25SpectralGauge
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open SpectralCofactorSource SpectralCofactorBilinear
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- Adjugate coefficients transform under the same diagonal gauges,
including at singular values of the reference scalar. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem adjCoeff_diagonal (a : K) (d e : Fin 4 → K)
    (P Q : M4 (K:=K)) (i : Fin 4) :
    adjCoeff (a • (Matrix.diagonal d*P*Matrix.diagonal e))
      (a • (Matrix.diagonal d*Q*Matrix.diagonal e)) i =
      a^3 • (adj4 (Matrix.diagonal e)*adjCoeff P Q i*
        adj4 (Matrix.diagonal d)) := by
  ext j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [adjCoeff,adj4,minorCoeff,row,SmallDet.det3,
      Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.diagonal_apply,
      Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,
      Fin.sum_univ_succ,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem padj_scale (a : K) (O : M4 (K:=K)) :
    padj (a • O)=a • padj O := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,Matrix.smul_apply,smul_eq_mul] <;> ring

/-- Gauge transport of the bilinear cofactor. The two column
adjugates are removed by the adjugate equations and cyclicity
of trace; the row adjugates are removed by the complementary
compound identity. -/
theorem cofactor_gauge (D C O Z P Q : M4 (K:=K)) (a b rho : K)
    (O' : M4 (K:=K)) (hO : O.transpose= -O)
    (hD : D.transpose*O*D=rho • O') :
    cofactorForm O (b • (C.transpose*Z*C))
      (a^3 • (adj4 C*P*adj4 D))
      (a^3 • (adj4 C*Q*adj4 D)) =
      (a^6*b*D.det*rho*C.det^2)*cofactorForm O' Z P Q := by
  have hrow := adj_congruence D O hO
  rw [hD,padj_scale,smul_smul] at hrow
  have hcol : (adj4 C).transpose*C.transpose=C.det • (1 : M4 (K:=K)) := by
    rw [← Matrix.transpose_mul,adj4_right,Matrix.transpose_smul,Matrix.transpose_one]
  have hc : C*adj4 C=C.det • (1 : M4 (K:=K)) := adj4_right C
  have hinner :
      (adj4 C*P*adj4 D)*padj O*(adj4 C*Q*adj4 D).transpose*
        (C.transpose*Z*C) =
      adj4 C*P*(adj4 D*padj O*(adj4 D).transpose)*Q.transpose*
        ((adj4 C).transpose*C.transpose)*Z*C := by
    simp only [Matrix.transpose_mul]
    noncomm_ring
  unfold cofactorForm
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,smul_eq_mul]
  rw [hinner,hrow,hcol]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul,mul_one,
    Matrix.trace_smul,smul_eq_mul]
  have hcycle :
      Matrix.trace (adj4 C*P*padj O'*Q.transpose*Z*C)=
      C.det*Matrix.trace (P*padj O'*Q.transpose*Z) := by
    calc
      _ = Matrix.trace (C*(adj4 C*P*padj O'*Q.transpose*Z)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((C*adj4 C)*P*padj O'*Q.transpose*Z) := by
        congr 1
        noncomm_ring
      _ = _ := by
        rw [hc]
        simp [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  rw [hcycle]
  ring

def rawAdj (p : Base K) (i : Fin 4) : M4 :=
  adjCoeff (p0 p) (p1 p) i

def rawForm (p : Base K) (i j : Fin 4) : K :=
  cofactorForm (rr p) (tiny p) (rawAdj p i) (rawAdj p j)

def rawCoeff (p : Base K) (i j : Fin 4) : K :=
  rawForm p i j-rawForm (flip p) i j

def commonScale (p : Base K) : K :=
  (recDen p)⁻¹^6*(zWeight p*zScale p)*(rec p).det*
    rrFactor p*(col p).det^2

theorem commonScale_flip (p : Base K) : commonScale (flip p)=commonScale p := by
  have hd : rec (flip p)=rec p := rfl
  have hr : rrFactor (flip p)=rrFactor p := rfl
  rw [commonScale,commonScale,recDen_flip,inv_neg,zWeight_flip,
    zScale_flip,hd,hr,col_flip]
  ring

/-- Exact descent of the reduced coefficient into a single physical
parity block. The reduced matrices retain the original source
variables, including both independent s and r variables. -/
theorem block_cofactor (p : Base K) (u : UnitOpen p) (hr : p.r≠0)
    (i j : Fin 4) (hs : (omega p).transpose= -omega p) :
    cofactorForm (omega p) (zWeight p • (col p*zNumer p*col p))
      (adjCoeff (receiver p 0) (receiver p 1) i)
      (adjCoeff (receiver p 0) (receiver p 1) j) =
      commonScale p*rawForm p i j := by
  rw [rec0 p u,rec1 p u]
  have ha (k : Fin 4) :
      adjCoeff ((recDen p)⁻¹ • (rec p*p0 p*col p))
        ((recDen p)⁻¹ • (rec p*p1 p*col p)) k =
      (recDen p)⁻¹^3 • (adj4 (col p)*rawAdj p k*adj4 (rec p)) :=
    adjCoeff_diagonal _ _ _ _ _ _
  rw [ha i,ha j,z_factor p hr]
  simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  have hD : (rec p).transpose*omega p*rec p=rrFactor p • rr p := by
    rw [rec_transpose]
    exact rr_binding p
  have he := cofactor_gauge (rec p) (col p) (omega p) (tiny p)
    (rawAdj p i) (rawAdj p j) (recDen p)⁻¹ (zWeight p*zScale p)
    (rrFactor p) (rr p) hs hD
  rw [col_transpose p] at he
  exact he

/-- Both parity blocks carry exactly the same scalar. Consequently
the remaining certificate is an identity in the reduced polynomial
matrices, not a rational expression in the physical 8 by 8 matrices. -/
theorem physical_coeff_gauge (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (i j : Fin 4) :
    physicalCoeff b i j=commonScale b.physical*rawCoeff b.physical i j := by
  obtain ⟨hz0,hz1⟩ := Z_blocks b u hd hc
  have hs0 : (omega b.physical).transpose= -omega b.physical := by
    rw [← (omega_block b.physical).1]
    exact omega_block_skew b 0
  have hs1 : (omega (flip b.physical)).transpose= -omega (flip b.physical) := by
    rw [← (omega_block b.physical).2]
    exact omega_block_skew b 1
  unfold physicalCoeff sourceCoeff
  change cofactorForm (block (Om b.physical) 0) (block (PhysicalReference.weightedZ b) 0)
      (adjCoeff (block (R b.physical 0) 0) (block (R b.physical 1) 0) i)
      (adjCoeff (block (R b.physical 0) 0) (block (R b.physical 1) 0) j)-
    cofactorForm (block (Om b.physical) 1) (block (PhysicalReference.weightedZ b) 1)
      (adjCoeff (block (R b.physical 0) 1) (block (R b.physical 1) 1) i)
      (adjCoeff (block (R b.physical 0) 1) (block (R b.physical 1) 1) j)=_
  rw [(omega_block b.physical).1,(omega_block b.physical).2,hz0,hz1,
    (block_receiver b.physical 0 (by decide)).1,
    (block_receiver b.physical 0 (by decide)).2,
    (block_receiver b.physical 1 (by decide)).1,
    (block_receiver b.physical 1 (by decide)).2,
    block_cofactor b.physical u hr i j hs0,
    block_cofactor (flip b.physical) u.flip (neg_ne_zero.mpr hr) i j hs1,
    commonScale_flip,rawCoeff]
  ring

end Brent.Paper2.Nonlinear.Receiving.Agent25SpectralGauge
