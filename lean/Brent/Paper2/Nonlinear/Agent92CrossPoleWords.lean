import Brent.Paper2.Nonlinear.Agent69CommonPolynomialPole
import Brent.Paper2.Nonlinear.Agent78GraphRemainderBoundary

/-! Agent 56: reduce the actual homogeneous pole to ordinary
four-by-four matrix words. The complementary compounds disappear.
The two characteristic coefficients are balanced by the actual
reference determinant identity, and the eta slot is an actual
donor intertwiner. No graph-root evaluation or derivative vanishing
is assumed. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent92CrossPole
open PhysicalSource SourceAlternating SpectralCofactorSource
open Agent35CrossComplement Agent69CommonPolynomial
open ActualDonorCancellation ActualDonorDivision CubicBalance
open DonorDivisionActualCoefficients
open Agent78GraphRemainder
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def tr4 (A : M4 (K:=K)) : K :=
  A 0 0 + A 1 1 + A 2 2 + A 3 3

def third4 (A : M4 (K:=K)) : K :=
  SmallDet.det3 (A.submatrix (0 : Fin 4).succAbove (0 : Fin 4).succAbove) +
  SmallDet.det3 (A.submatrix (1 : Fin 4).succAbove (1 : Fin 4).succAbove) +
  SmallDet.det3 (A.submatrix (2 : Fin 4).succAbove (2 : Fin 4).succAbove) +
  SmallDet.det3 (A.submatrix (3 : Fin 4).succAbove (3 : Fin 4).succAbove)

theorem tr4_transpose (A : M4 (K:=K)) : tr4 A.transpose=tr4 A := rfl

theorem second_transpose (A : M4 (K:=K)) :
    SmallDet.c2 A.transpose=SmallDet.c2 A := by
  simp [SmallDet.c2,SmallDet.principal2,Matrix.transpose_apply] <;> ring

/-- The complementary first compound is the exterior-square
infinitesimal adjugate; this holds even at a singular A. -/
theorem compound1_words (A W : M4 (K:=K))
    (hW : W.transpose = -W) :
    compound1 A W=tr4 A • W-A*W-W*A.transpose := by
  rw [skew_of_transpose W hW]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compound1,tr4,padj,entries,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,Matrix.transpose_apply,
      Matrix.mul_apply,Matrix.add_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ] <;> ring

/-- The complementary second compound has a degree-two word
formula. Neither an inverse nor a determinant division occurs. -/
theorem compound0_words (A W : M4 (K:=K))
    (hW : W.transpose = -W) :
    compound0 A W=
      SmallDet.c2 A • W-tr4 A • (A*W+W*A.transpose)+
        A*A*W+A*W*A.transpose+W*A.transpose*A.transpose := by
  rw [skew_of_transpose W hW]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [compound0,tr4,SmallDet.c2,SmallDet.principal2,
      padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,Matrix.transpose_apply,Matrix.mul_apply,
      Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
      smul_eq_mul,Fin.sum_univ_succ] <;> ring

theorem adjCoeff_two_words (A : M4 (K:=K)) :
    adjCoeff A 1 2=tr4 A • (1 : M4)-A := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adjCoeff,minorCoeff,SpectralCofactorSource.row,SmallDet.det3,
      tr4,Matrix.submatrix_apply,Matrix.one_apply,Matrix.sub_apply,
      Matrix.smul_apply,smul_eq_mul,Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

theorem shifted_det_words (A : M4 (K:=K)) (x : K) :
    (A+x • (1 : M4)).det =
      x^4+tr4 A*x^3+SmallDet.c2 A*x^2+third4 A*x+A.det := by
  rw [← SmallDet.det4_eq,← SmallDet.det4_eq]
  simp [SmallDet.det4,SmallDet.det3,SmallDet.c2,SmallDet.principal2,
    tr4,third4,Matrix.submatrix_apply,Matrix.one_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ,
    Fin.succAbove,Fin.castSucc,Fin.succ] <;> ring

/-- The exact balanced physical quartic forces equality of the
linear and quadratic elementary symmetric coefficients. The
five evaluation arguments are used only on an already proved
identity over the entire characteristic-zero field. -/
theorem physical_trace_second (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) :
    tr4 (block (X b) 0)=tr4 (block (X b) 1) ∧
    SmallDet.c2 (block (X b) 0)=SmallDet.c2 (block (X b) 1) := by
  let A := block (X b) 0
  let B := block (X b) 1
  have e (x : K) : (A+x • (1 : M4)).det=(B+x • (1 : M4)).det := by
    simpa only [A,B,blockF,shifted_block] using blockF_common b u hd hR hO x
  have e0 : A.det=B.det := by simpa using e 0
  have e1 := e 1
  have em1 := e (-1)
  have e2 := e 2
  have em2 := e (-2)
  rw [shifted_det_words,shifted_det_words] at e1 em1 e2 em2
  have ht : (12 : K)*(tr4 A-tr4 B)=0 := by
    linear_combination e2-em2-2*e1+2*em1
  have hs : (2 : K)*(SmallDet.c2 A-SmallDet.c2 B)=0 := by
    linear_combination e1+em1-2*e0
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left (by norm_num)),
    sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by norm_num))⟩

/-- The actual eta coefficient, not an arbitrary fitted V1,
intertwines the two physical X blocks. -/
theorem actual_eta_intertwiner (b : GraphBase K)
    (u : UnitOpen b.physical)
    (hdelta : DonorAlgebra.delta b.physical≠0)
    (hd : (D b.physical 1).det≠0) (h g k : Fin 2) :
    (actualAxisData b h g k).A*(actualAxisData b h g k).V1=
      (actualAxisData b h g k).V1*(actualAxisData b h g k).Ar := by
  have he := even_X b hd
  have hh := congrArg (fun M : M8 (K:=K) => blockAt M g k)
    (fullMix_norm_commute b u hdelta (etaMatrix b) h).eq
  rw [blockAt_left_even _ _ he,blockAt_right_even _ _ he] at hh
  simpa only [actualAxisData,E] using hh

def poleM (d : AxisData K) : M4 := d.O*d.V1*d.Zr

def poleN (d : AxisData K) : M4 := d.O*d.V1*d.Ar*d.Zr

def poleH (d : AxisData K) : M4 :=
  d.A.transpose*poleM d+poleM d*d.Ar.transpose+
    poleN d-tr4 d.A • poleM d

/-- The donor part of the linear compound is a single
transposed intertwiner defect. -/
theorem pair1_eta_words (d : AxisData K)
    (hO : d.O.transpose = -d.O) (hZ : d.Zr.transpose = -d.Zr)
    (ht : tr4 d.A=tr4 d.Ar) (hV : d.A*d.V1=d.V1*d.Ar) :
    pair1 d d.V1= -(d.A.transpose*poleM d-poleM d*d.Ar.transpose) := by
  have hm : d.O*d.A*d.V1*d.Zr=d.O*d.V1*d.Ar*d.Zr := by
    calc
      _ = d.O*(d.A*d.V1)*d.Zr := by noncomm_ring
      _ = _ := by rw [hV]; noncomm_ring
  rw [pair1,compound1_words _ _ hO,compound1_words _ _ hZ,
    tr4_transpose,Matrix.transpose_transpose,ht]
  simp only [poleM,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,← mul_assoc]
  rw [hm]
  abel

/-- The quadratic compound is the same defect operator applied
to an explicit degree-one matrix word. In particular both eta
terms use the same physical block orientation. -/
theorem pair0_eta_words (d : AxisData K)
    (hO : d.O.transpose = -d.O) (hZ : d.Zr.transpose = -d.Zr)
    (ht : tr4 d.A=tr4 d.Ar)
    (hs : SmallDet.c2 d.A=SmallDet.c2 d.Ar)
    (hV : d.A*d.V1=d.V1*d.Ar) :
    pair0 d d.V1=d.A.transpose*poleH d-poleH d*d.Ar.transpose := by
  have hm : d.O*d.A*d.V1*d.Zr=d.O*d.V1*d.Ar*d.Zr := by
    calc
      _ = d.O*(d.A*d.V1)*d.Zr := by noncomm_ring
      _ = _ := by rw [hV]; noncomm_ring
  have hma : d.A.transpose*d.O*d.A*d.V1*d.Zr=
      d.A.transpose*d.O*d.V1*d.Ar*d.Zr := by
    calc
      _ = d.A.transpose*d.O*(d.A*d.V1)*d.Zr := by noncomm_ring
      _ = _ := by rw [hV]; noncomm_ring
  have hmb : d.O*d.A*d.A*d.V1*d.Zr=d.O*d.V1*d.Ar*d.Ar*d.Zr := by
    calc
      _ = d.O*(d.A*(d.A*d.V1))*d.Zr := by noncomm_ring
      _ = d.O*(d.A*(d.V1*d.Ar))*d.Zr := by rw [hV]
      _ = d.O*((d.A*d.V1)*d.Ar)*d.Zr := by noncomm_ring
      _ = _ := by rw [hV]; noncomm_ring
  rw [pair0,compound0_words _ _ hO,compound0_words _ _ hZ,
    second_transpose,tr4_transpose,Matrix.transpose_transpose,ht,hs]
  simp only [poleH,poleM,poleN,ht,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,← mul_assoc]
  rw [hm,hma,hmb]
  abel

theorem c2_eta_words (d : AxisData K)
    (ht : tr4 d.A=tr4 d.Ar) (hO : d.O*d.Oi=1)
    (hZ : d.Zir*d.Zr=1) :
    c2 d= -(d.O*d.A*d.Oi*d.Y)+d.Y*d.Zir*d.Ar*d.Zr := by
  simp only [c2,adjDiff,adjCoeff_two_words,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,ht]
  rw [hO,one_mul,show d.Y*d.Zir*d.Zr=d.Y by rw [mul_assoc,hZ,mul_one]]
  abel

def poleWord (d : AxisData K) (p n : K) : M4 :=
  d.rho • (d.Zi*(p • d.A-1)*d.Oi*d.Y-
    d.Y*d.Zir*(p • d.Ar-1)*d.Oir)+
  (d.A.transpose*(p • poleH d+poleM d)-
    (p • poleH d+poleM d)*d.Ar.transpose)+
  (d.ec*(1+p*n)) • (-(d.O*d.A*d.Oi*d.Y)+d.Y*d.Zir*d.Ar*d.Zr)

theorem pole_words (d : AxisData K) (p n : K)
    (hO : d.O.transpose = -d.O) (hZ : d.Zr.transpose = -d.Zr)
    (hiO : d.O*d.Oi=1) (hiZ : d.Zir*d.Zr=1)
    (ht : tr4 d.A=tr4 d.Ar) (hs : SmallDet.c2 d.A=SmallDet.c2 d.Ar)
    (hV : d.A*d.V1=d.V1*d.Ar) :
    poleResidual d p n=poleWord d p n := by
  rw [poleResidual,b01,b11,pair0_eta_words d hO hZ ht hs hV,
    pair1_eta_words d hO hZ ht hV,c2_eta_words d ht hiO hiZ]
  simp only [poleWord,first,mul_one,one_mul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_sub,smul_smul,← mul_assoc]
  module

/-- On the original physical open chart the word identity has
no additional assumptions on a compound, trace, or intertwiner. -/
theorem actual_pole_words {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0) (h g k : Fin 2) :
    actualPole b h g k=poleWord (actualAxisData b h g k)
      (rulingRatio b) (-(cg b.physical+b.A*rulingRatio b)) := by
  have hd := donorRefUnit b o.graph.physical o.donor
  have hc := ActualRulingRatio.cgDen_ne b o.graph
  have hu := fixedK_unit b hd o.Qunit hR hO
  have he := fixedK_even b hd hR hO
  obtain ⟨ht,hs⟩ := physical_trace_second b o.graph.physical hd hR hO
  have ht' : tr4 (block (X b) g)=tr4 (block (X b) k) := by
    fin_cases g <;> fin_cases k
    · rfl
    · exact ht
    · exact ht.symm
    · rfl
  have hs' : SmallDet.c2 (block (X b) g)=SmallDet.c2 (block (X b) k) := by
    fin_cases g <;> fin_cases k
    · rfl
    · exact hs
    · exact hs.symm
    · rfl
  unfold actualPole
  apply pole_words
  · exact omega_block_skew b g
  · exact fixedK_block_skew b o.graph.physical hd hc o.r hR hO k
  · exact inv_right _ (block_det_ne _ (omega_even _) hO g)
  · exact inv_left _ (block_det_ne _ he hu k)
  · exact ht'
  · exact hs'
  · exact actual_eta_intertwiner b o.graph.physical o.donor hd h g k

/-- The same actual pole uses only the frozen boundary donor
rows: etaMatrix and its expanded archived correction are absent
from the V1 slot. This is an exact rewrite, not a sampled zero. -/
theorem actual_pole_boundary_words {b : GraphBase K} {v : Input K} {l m : K}
    (o : OpenChart b v l m)
    (hR : (R b.physical 1).det≠0)
    (hO : (Om b.physical).det≠0)
    (hEta : EtaDivisionData.etaDen b.physical≠0) (h g k : Fin 2) :
    actualPole b h g k=poleWord (boundaryData b h g k)
      (rulingRatio b) (-(cg b.physical+b.A*rulingRatio b)) := by
  have hl : (Lrow b 1).det≠0 := by
    rw [Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  rw [boundaryData_exact b o.graph (donorRefUnit b o.graph.physical o.donor)
    hl o.r hEta o.Qunit h g k]
  exact actual_pole_words o hR hO h g k

end
end Brent.Paper2.Nonlinear.Receiving.Agent92CrossPole
