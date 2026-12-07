import Brent.Paper2.Nonlinear.FirstJetNormalizedDiagonal
import Brent.Paper2.Residual.ActualOddElimination
import Brent.Paper2.Residual.RelativeEvenDerivative

/-! Exact first-order path in the root-free physical receiving
equations. We use dual numbers only in denominator-cleared
equations; the Field-valued receiving function is not applied
to a non-field. The reciprocal factors at the graph diagonal
are explicit. -/
namespace Brent.Paper2.Nonlinear.Receiving.FirstJetPath
open scoped BigOperators
open PhysicalSource GraphReflection
open DonorDivisionBoundary DonorDivisionActualCoefficients
open FirstJetResolvent FirstJetPhysical FirstJetNormalizedDiagonal
open FirstJetCoefficient (oddIndex)
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def dj {m n : Nat} (A B : Matrix (Fin m) (Fin n) K) :
    Matrix (Fin m) (Fin n) (DualNumber K) :=
  fun i j => ⟨A i j,B i j⟩

theorem dj_mul {m n k : Nat}
    (A B : Matrix (Fin m) (Fin n) K)
    (C D' : Matrix (Fin n) (Fin k) K) :
    dj A B*dj C D'=dj (A*C) (A*D'+B*C) := by
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [dj,Matrix.mul_apply,Matrix.add_apply,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,Finset.sum_add_distrib,smul_eq_mul,mul_comm]

theorem dj_smul {m n : Nat} (a c : K)
    (A B : Matrix (Fin m) (Fin n) K) :
    (⟨a,c⟩ : DualNumber K) • dj A B=dj (a • A) (a • B+c • A) := by
  ext i j
  apply TrivSqZeroExt.ext <;>
    simp [dj,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
      TrivSqZeroExt.fst_mul,DualNumber.snd_mul,mul_comm,add_comm]

theorem dj_add {m n : Nat}
    (A B C D' : Matrix (Fin m) (Fin n) K) :
    dj A B+dj C D'=dj (A+C) (B+D') := by
  ext i j
  rfl

def p0 (b : GraphBase K) : K := ruling b (gauge b) 0
def p1 (b : GraphBase K) : K := ruling b (gauge b) 1
def epsU (b : GraphBase K) : DualNumber K := ⟨0,(p0 b)⁻¹⟩
def epsA (_ : GraphBase K) : DualNumber K := 0
def epsB (b : GraphBase K) (l : K) : DualNumber K := ⟨b.A⁻¹,l/b.A⟩

def dir (b : GraphBase K) (t : K) : M8 (K:=K) := 1-t • X b

def epsS (b : GraphBase K) (t : K) :
    Matrix (Fin 8) (Fin 8) (DualNumber K) := dj (Q b) (dir b t)

def epsL (b : GraphBase K) (t : K) :
    Matrix (Fin 8) (Fin 8) (DualNumber K) :=
  dj 1 (-(inv (Q b)*dir b t))

/-- The S jet is the actual ruling expression with normalized
velocity du=1/p0. -/
theorem S_binding (b : GraphBase K) (hp : p0 b≠0) :
    dj (Q b) 0+epsU b • dj
      (p0 b • (1 : M8)-p1 b • X b) 0=
      epsS b (PhysicalReference.rulingRatio b) := by
  rw [epsU,dj_smul,dj_add]
  simp only [zero_smul,zero_add,add_zero,epsS,dir,smul_sub,smul_smul]
  have h : PhysicalReference.rulingRatio b=(p0 b)⁻¹*p1 b := by
    unfold PhysicalReference.rulingRatio p0 p1
    ring
  rw [inv_mul_cancel₀ hp,one_smul,← h]

/-- First-order inverse equation, with actual constant reference Q. -/
theorem L_binding (b : GraphBase K) (t : K)
    (hQ : (Q b).det≠0) :
    epsS b t*epsL b t=dj (Q b) 0 := by
  rw [epsS,epsL,dj_mul,mul_one,mul_neg,← mul_assoc,inv_right _ hQ,
    one_mul,neg_add_cancel]

def even0 (b : GraphBase K) : M2 (K:=K) := !![0,-1;b.A⁻¹,0]
def even1 (b : GraphBase K) (l : K) : M2 (K:=K) := !![0,b.A⁻¹-l;l/b.A,0]

def mnJet (b : GraphBase K) (l : K) : DualNumber K :=
  epsA b*((⟨-cg b.physical,0⟩ : DualNumber K)-
      epsU b*⟨p1 b,0⟩)+
    epsB b l*(epsU b*⟨p0 b,0⟩-⟨b.A,0⟩)

theorem mn_binding (b : GraphBase K) (ha : b.A≠0) (hp : p0 b≠0) (l : K) :
    mnJet b l=⟨-1,b.A⁻¹-l⟩ := by
  apply TrivSqZeroExt.ext <;>
    simp [mnJet,epsA,epsB,epsU,TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul,smul_eq_mul,ha,hp,div_eq_mul_inv] <;>
    field_simp [ha,hp] <;> ring

def odd0 (b : GraphBase K) : M2 (K:=K) := q0 b • even0 b

def odd1 (b : GraphBase K) (l : K) : M2 (K:=K) :=
  (l/b.A) • boundaryMatrix b 2+b.A⁻¹ • etaMatrix b

def qo1 (b : GraphBase K) (l : K) : K :=
  (l/b.A)*boundaryRow b (gauge b) 2 0

def epsQO (b : GraphBase K) (l : K) : DualNumber K := ⟨q0 b,qo1 b l⟩

def normOdd1 (b : GraphBase K) (l : K) : M2 (K:=K) :=
  (-l/(q0 b)) • (-(even0 b))+
    (1/(b.A*q0 b)) • etaMatrix b

theorem q0_ne (b : GraphBase K) (u : GraphOpen b) : q0 b≠0 :=
  neg_ne_zero.mpr (inv_ne_zero (lv_ne b u))

theorem boundaryC (b : GraphBase K) (u : GraphOpen b) :
    boundaryMatrix b 2=(b.A*q0 b) • even0 b := by
  unfold boundaryMatrix
  rw [boundary_b b u]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q0,even0,Matrix.smul_apply,smul_eq_mul] <;>
    field_simp [u.physical.A,lv_ne b u] <;> ring

/-- At the actual graph diagonal, the scalar odd denominator
is q0=-1/lv, not the zero-section denominator +1/lv. -/
theorem qo0_binding (b : GraphBase K) (u : GraphOpen b) :
    1+b.A⁻¹*boundaryRow b (gauge b) 2 0=q0 b := by
  rw [boundary_b b u]
  simp [q0]
  field_simp [u.physical.A,lv_ne b u]
  ring

theorem qo1_binding (b : GraphBase K) (u : GraphOpen b) (l : K) :
    qo1 b l=l*(q0 b-1) := by
  unfold qo1
  have h:=qo0_binding b u
  field_simp [u.physical.A] at h ⊢
  linear_combination l*h

/-- The polynomial expression for the actual odd numerator is
a*boundaryA+b*boundaryC+u*(b*p0-a*p1)*eta. This is the dual
evaluation of ActualOddElimination.oddMix_boundary. -/
theorem odd_numerator_binding (b : GraphBase K) (u : GraphOpen b)
    (hp : p0 b≠0) (l : K) :
    epsA b • dj (boundaryMatrix b 0) 0+
    epsB b l • dj (boundaryMatrix b 2) 0+
    (epsU b*(epsB b l*⟨p0 b,0⟩-epsA b*⟨p1 b,0⟩)) •
      dj (etaMatrix b) 0=dj (odd0 b) (odd1 b l) := by
  have hu : epsU b*(epsB b l*⟨p0 b,0⟩-epsA b*⟨p1 b,0⟩)=
      (⟨0,b.A⁻¹⟩ : DualNumber K) := by
    apply TrivSqZeroExt.ext <;>
      simp [epsU,epsA,epsB,TrivSqZeroExt.fst_mul,DualNumber.snd_mul,
        smul_eq_mul,hp] <;> field_simp [hp] <;> ring
  rw [hu]
  change (⟨0,0⟩ : DualNumber K) • _+_+_ = _
  simp only [epsB,dj_smul,dj_add,zero_smul,zero_add,add_zero]
  have hc : b.A⁻¹ • boundaryMatrix b 2=odd0 b := by
    rw [boundaryC b u,smul_smul,odd0,← mul_assoc,inv_mul_cancel₀ u.physical.A,one_mul]
  rw [hc]
  rfl

/-- Exact quotient rule for the odd correction, keeping its
nonzero scalar denominator. -/
theorem odd_quotient_binding (b : GraphBase K) (u : GraphOpen b) (l : K) :
    epsQO b l • dj (even0 b) (normOdd1 b l)=dj (odd0 b) (odd1 b l) := by
  rw [epsQO,dj_smul]
  congr 1
  unfold normOdd1 odd1
  rw [boundaryC b u,qo1_binding b u]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  field_simp [q0_ne b u,u.physical.A]
  ring

theorem J_even0 (b : GraphBase K) (ha : b.A≠0) :
    (gauge b).J*even0 b= -(1 : M2) := by
  rw [ActualDonorCompatibility.J_eq]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [even0,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,ha]

/-- After applying the fixed vertex J, the quotient derivative
is exactly the odd coefficient used in C195. -/
theorem odd_vertex_derivative (b : GraphBase K) (u : GraphOpen b) (l : K) :
    (gauge b).Vo*(gauge b).J*normOdd1 b l=
      (-l/q0 b) • (gauge b).Vo+
        (1/(b.A*q0 b)) • ((gauge b).Vo*(gauge b).J*etaMatrix b) := by
  unfold normOdd1
  rw [Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Matrix.mul_neg,
    mul_assoc,J_even0 b u.physical.A,neg_neg,mul_one]

def slope (b : GraphBase K) (t : K) : K :=
  ell b t/EtaDivisionData.etaDen b.physical

/-- This is the odd slice derivative of R+L*(Ao/qo)*D before
the fixed graph-vertex transformation. The base Ao/qo and its
derivative have been certified by odd_quotient_binding. -/
def receivingDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 (K:=K) :=
  (-(inv (Q b)*dir b t))*mix2 (even0 b) (D b.physical) (oddIndex h)+
    mix2 (normOdd1 b (slope b t)) (D b.physical) (oddIndex h)

def transformedDot (b : GraphBase K) (t : K) (h : Fin 2) : M8 (K:=K) :=
  mix2 ((gauge b).Vo*(gauge b).J)
    (fun k => receivingDot b t (Fin.ofNat 2 k.val)) (oddIndex h)

/-- The physical odd derivative after the fixed vertex gauge
is precisely the archived D-scaled matrix, not an unrelated
matrix with matching diagonal entries. -/
theorem transformed_binding (b : GraphBase K) (u : GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hr : b.physical.r≠0)
    (hl : (ActualDonorDivision.Lrow b 1).det≠0)
    (hq : (Q b).det≠0) (he : EtaDivisionData.etaDen b.physical≠0)
    (t : K) (h : Fin 2) :
    EtaDivisionData.etaDen b.physical • transformedDot b t h=oddDot b t h := by
  let v := (gauge b).Vo
  let J := (gauge b).J
  let U := inv (Q b)*dir b t
  have hJ : v*J*even0 b= -v := by
    rw [mul_assoc,J_even0 b u.physical.A,Matrix.mul_neg,mul_one]
  have hV:=odd_vertex_derivative b u (slope b t)
  have hW (k : Fin 2) := fullStar_binding b u hd hr hl hq t (oddIndex k)
  have hs : EtaDivisionData.etaDen b.physical*slope b t=ell b t := by
    unfold slope
    field_simp [he]
  have hY := congrArg (fun M : M2 => EtaDivisionData.etaDen b.physical • M) hV
  have hc : EtaDivisionData.etaDen b.physical •
      (v*J*normOdd1 b (slope b t))=
      Y b-(ell b t/q0 b) • v := by
    change _=EtaDivisionData.etaDen b.physical •
      ((-slope b t/q0 b) • v+
        (1/(b.A*q0 b)) • (v*J*etaMatrix b)) at hY
    rw [smul_add,smul_smul,smul_smul] at hY
    have hs' : EtaDivisionData.etaDen b.physical*(-slope b t/q0 b)=
        -(ell b t/q0 b) := by
      rw [← hs]
      ring
    have hcoef : EtaDivisionData.etaDen b.physical*(1/(b.A*q0 b))=
        EtaDivisionData.etaDen b.physical/(b.A*q0 b) := by ring
    rw [hs',hcoef] at hY
    simpa only [Y,v,J,neg_smul,sub_eq_add_neg,add_comm] using hY
  have hh₀ : transformedDot b t h=
      (-U)*mix2 (v*J) (fun k => mix2 (even0 b) (D b.physical) k) (oddIndex h)+
      mix2 (v*J) (fun k => mix2 (normOdd1 b (slope b t)) (D b.physical) k)
        (oddIndex h) := by
    fin_cases h <;>
      simp [transformedDot,receivingDot,mix2,oddIndex,Fin.sum_univ_two,Fin.ofNat,
        Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_mul,smul_add,
        smul_smul,U,v,J] <;> module
  have hh : transformedDot b t h=
      U*mix2 v (D b.physical) (oddIndex h)+
      mix2 (v*J*normOdd1 b (slope b t)) (D b.physical) (oddIndex h) := by
    rw [hh₀,ActualDonorCompatibility.mix2_comp,ActualDonorCompatibility.mix2_comp,hJ]
    have hneg : mix2 (-v) (D b.physical) (oddIndex h)=
        -mix2 v (D b.physical) (oddIndex h) := by
      simp [mix2,Matrix.neg_apply,neg_smul,Finset.sum_neg_distrib]
    rw [hneg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  have hscale (M : M2) (q : K) :
      q • mix2 M (D b.physical) (oddIndex h)=
        mix2 (q • M) (D b.physical) (oddIndex h) := by
    simp [mix2,Finset.smul_sum,Matrix.smul_apply,smul_eq_mul,smul_smul]
  have hW' (k : Fin 2) :
      EtaDivisionData.etaDen b.physical • (U*D b.physical (oddIndex k))=
        fullStar b t (oddIndex k) := (hW k).symm
  rw [hh,smul_add,hscale,hc]
  unfold oddDot
  fin_cases h <;>
    simp [mix2,oddIndex,Fin.sum_univ_two,Fin.ofNat,Matrix.mul_add,
      Matrix.mul_smul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
      smul_add,smul_smul,← Matrix.smul_mul] <;>
    rw [← hW' 0,← hW' 1] <;>
    simp only [smul_smul] <;> module

/-- The constant point of the first-order path is the actual graph
diagonal, not the distinct rational zero section. -/
def diagonalInput (b : GraphBase K) : Input K := ⟨0,0,b.A⁻¹⟩

theorem diagonal_mn (b : GraphBase K) (u : GraphOpen b) :
    mn (EtaArchive.actualSource b) (diagonalInput b) = -1 := by
  simp [mn,diagonalInput,EtaArchive.actualSource,u.physical.A]

theorem diagonal_mix (b : GraphBase K) (j : Fin 4) :
    oddMix (EtaArchive.actualSource b) (diagonalInput b) j =
      b.A⁻¹*boundaryRow b (gauge b) 2 j := by
  rw [ActualOddElimination.mix_entry]
  simp [diagonalInput]

theorem diagonal_qo (b : GraphBase K) (u : GraphOpen b) :
    qo (EtaArchive.actualSource b) (diagonalInput b)=q0 b := by
  unfold qo
  rw [diagonal_mix]
  exact qo0_binding b u

/-- The four coefficients after the actual odd denominator has
been inverted. The eta correction cancels at u=0. -/
theorem diagonal_odd_weights (b : GraphBase K) (u : GraphOpen b) :
    (q0 b)⁻¹*oddMix (EtaArchive.actualSource b) (diagonalInput b) 1=0 ∧
    (q0 b)⁻¹*oddMix (EtaArchive.actualSource b) (diagonalInput b) 2= -1 ∧
    (q0 b)⁻¹*oddMix (EtaArchive.actualSource b) (diagonalInput b) 3=b.A⁻¹ := by
  simp only [diagonal_mix,boundary_b b u]
  simp [q0] <;>
    field_simp [u.physical.A,lv_ne b u] <;> ring

/-- Constant-term identification of the physical first-order path
with the actual root-free receiving family. -/
theorem receiving_diagonal (b : GraphBase K) (u : GraphOpen b)
    (hQ : (Q b).det≠0) (h : Fin 4) :
    receiving (EtaArchive.actualSource b) (diagonalInput b) h=
      R b.physical h+ActualDonorCompatibility.extra b h := by
  have hL : L (EtaArchive.actualSource b) (diagonalInput b)=1 :=
    boundary_L (EtaArchive.actualSource b) 0 b.A⁻¹ hQ
  obtain ⟨h1,h2,h3⟩ := diagonal_odd_weights b u
  fin_cases h <;>
    simp [receiving,cache_eq,hL,diagonalInput,diagonal_mn b u,
      diagonal_qo b u,ActualDonorCompatibility.extra,smul_add,smul_smul,
      h1,h2,h3,neg_smul,sub_eq_add_neg]

/-- The base value of the differentiated vertex transform is
exactly the original graded graph shift, in both parity blocks. -/
theorem transformed_diagonal (b : GraphBase K) (u : GraphOpen b)
    (hQ : (Q b).det≠0) (h : Fin 4) :
    mix2 (ActualDonorCompatibility.Vpair b h*(gauge b).J)
      (receiving (EtaArchive.actualSource b) (diagonalInput b)) h=
      OriginalTotal.shiftFromPhysical b.physical h := by
  simp_rw [receiving_diagonal b u hQ]
  exact ActualDonorCompatibility.vertex_binding b u h

end Brent.Paper2.Nonlinear.Receiving.FirstJetPath
