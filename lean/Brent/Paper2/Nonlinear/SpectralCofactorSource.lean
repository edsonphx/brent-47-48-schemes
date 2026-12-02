import Brent.Paper2.Nonlinear.SpectralCofactorBilinear

/-! The cofactor is built from the actual receiving pencil, with
a Pfaffian adjugate of Omega in place of its inverse. The latter
choice gives a polynomial diagonal identity even at singular
reference values. Only the final interpretation as a normalized
trace requires units. -/
namespace Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
open PhysicalSource CubicBalance SourceAlternating SourceAffineBinding
open ActualAffineInverse ActualPureCubic ActualMixedCubic ActualSpectralTrace
open PhysicalReference (refR refU refJ0 weightedZ)
open SpectralCofactorBilinear
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def adj4 (A : M4 (K:=K)) : M4 (K:=K) :=
  fun i j => (-1)^(i.val+j.val)*SmallDet.det3 (A.submatrix j.succAbove i.succAbove)

set_option maxHeartbeats 0 in
theorem adj4_right (A : M4 (K:=K)) : A*adj4 A=A.det • (1 : M4) := by
  rw [← SmallDet.det4_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj4,SmallDet.det4,SmallDet.det3,Matrix.mul_apply,
      Matrix.submatrix_apply,Matrix.smul_apply,Matrix.one_apply,
      Fin.sum_univ_succ,Fin.succAbove,Fin.succ,Fin.castSucc,smul_eq_mul] <;> ring

theorem adj4_inverse (A : M4 (K:=K)) (hA : A.det≠0) :
    adj4 A=A.det • inv A := by
  have h := congrArg (fun X : M4 (K:=K) => inv A*X) (adj4_right A)
  rw [← mul_assoc,inv_left _ hA,one_mul,Matrix.mul_smul,mul_one] at h
  exact h

def row (A B : Matrix (Fin 3) (Fin 3) K) (r : Fin 3 → Bool) :
    Matrix (Fin 3) (Fin 3) K := fun i j => if r i then B i j else A i j

def minorCoeff (A B : Matrix (Fin 3) (Fin 3) K) (i : Fin 4) : K :=
  ![SmallDet.det3 A,
    SmallDet.det3 (row A B ![true,false,false])+
      SmallDet.det3 (row A B ![false,true,false])+
      SmallDet.det3 (row A B ![false,false,true]),
    SmallDet.det3 (row A B ![true,true,false])+
      SmallDet.det3 (row A B ![true,false,true])+
      SmallDet.det3 (row A B ![false,true,true]),
    SmallDet.det3 B] i

theorem minor_expansion (A B : Matrix (Fin 3) (Fin 3) K) (x : K) :
    SmallDet.det3 (A+x • B)=∑ i : Fin 4, minorCoeff A B i*x^i.val := by
  simp [minorCoeff,row,SmallDet.det3,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul,Fin.sum_univ_succ] <;> ring

def adjCoeff (A B : M4 (K:=K)) (i : Fin 4) : M4 (K:=K) :=
  fun j k => (-1)^(j.val+k.val)*
    minorCoeff (A.submatrix k.succAbove j.succAbove)
      (B.submatrix k.succAbove j.succAbove) i

theorem adj_expand (A B : M4 (K:=K)) (x : K) :
    adj4 (A+x • B)=∑ i : Fin 4,x^i.val • adjCoeff A B i := by
  ext j k
  have h := minor_expansion (A.submatrix k.succAbove j.succAbove)
    (B.submatrix k.succAbove j.succAbove) x
  change (-1)^(j.val+k.val)*
    SmallDet.det3 (A.submatrix k.succAbove j.succAbove+
      x • B.submatrix k.succAbove j.succAbove)=_
  rw [h,Finset.mul_sum]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,adjCoeff]
  apply Finset.sum_congr rfl
  intro i _
  ring

def padj (O : M4 (K:=K)) : M4 (K:=K) := PfaffianAdjugate.adj (entries O)

theorem padj_skew (O : M4 (K:=K)) : (padj O).transpose= -padj O := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [padj,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,Matrix.transpose_apply,Matrix.neg_apply]

/-- Complementary compound identity, with no nonsingularity
assumption on the receiver matrix. This is a polynomial
congruence of degree six in its sixteen independent entries. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem adj_congruence (A O : M4 (K:=K)) (hO : O.transpose= -O) :
    adj4 A*padj O*(adj4 A).transpose=
      A.det • padj (A.transpose*O*A) := by
  rw [← SmallDet.det4_eq]
  rw [skew_of_transpose O hO]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [adj4,padj,entries,PfaffianAdjugate.adj,PfaffianAdjugate.star,
      SkewProduct.skew,SmallDet.det3,SmallDet.det4,Matrix.mul_apply,
      Matrix.transpose_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.submatrix_apply,Fin.sum_univ_succ,Fin.succAbove,
      Fin.castSucc,Fin.succ] <;> ring

def cofactorForm (O Z A B : M4 (K:=K)) : K :=
  Matrix.trace (A*padj O*B.transpose*Z)

theorem cofactor_symm (O Z A B : M4 (K:=K))
    (hZ : Z.transpose= -Z) :
    cofactorForm O Z A B=cofactorForm O Z B A := by
  unfold cofactorForm
  rw [← Matrix.trace_transpose (A*padj O*B.transpose*Z)]
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,hZ,padj_skew,
    Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  calc
    _ = Matrix.trace (Z*(B*padj O*A.transpose)) := by congr 1; noncomm_ring
    _ = _ := Matrix.trace_mul_comm _ _

theorem cofactor_diagonal (O Z A : M4 (K:=K))
    (hO : O.transpose= -O) (hZ : Z.transpose= -Z) :
    cofactorForm O Z (adj4 A) (adj4 A)=
      2*A.det*mixed (A.transpose*O*A) Z := by
  unfold cofactorForm
  rw [adj_congruence A O hO,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  unfold padj
  rw [adj_trace,hZ,sub_neg_eq_add,← two_smul,mixed_scale_left]
  have hh : mixed Z (A.transpose*O*A)=mixed (A.transpose*O*A) Z := by
    unfold mixed
    ring
  rw [hh]
  ring

def sourceCoeff (b : GraphBase K) (g i : Fin 4) : M4 (K:=K) :=
  adjCoeff (block (R b.physical 0) (Fin.ofNat 2 g.val))
    (block (R b.physical 1) (Fin.ofNat 2 g.val)) i

def physicalCoeff (b : GraphBase K) : SpectralCofactorBilinear.Coeff (K:=K) :=
  fun i j =>
    cofactorForm (block (Om b.physical) 0) (block (weightedZ b) 0)
      (sourceCoeff b 0 i) (sourceCoeff b 0 j)-
    cofactorForm (block (Om b.physical) 1) (block (weightedZ b) 1)
      (sourceCoeff b 1 i) (sourceCoeff b 1 j)

theorem source_expand (b : GraphBase K) (x : K) (g : Fin 2) :
    adj4 (block (refR b x) g)=
      ∑ i : Fin 4,x^i.val • sourceCoeff b (Fin.ofNat 4 g.val) i := by
  rw [refR,cache_eq,block_add,block_smul,adj_expand]
  fin_cases g <;> rfl

theorem evaluate_binding (b : GraphBase K) (x y : K) :
    evaluate (physicalCoeff b) x y=
      cofactorForm (block (Om b.physical) 0) (block (weightedZ b) 0)
        (adj4 (block (refR b x) 0)) (adj4 (block (refR b y) 0))-
      cofactorForm (block (Om b.physical) 1) (block (weightedZ b) 1)
        (adj4 (block (refR b x) 1)) (adj4 (block (refR b y) 1)) := by
  rw [source_expand b x 0,source_expand b x 1,
    source_expand b y 0,source_expand b y 1]
  simp [evaluate,physicalCoeff,cofactorForm,Fin.sum_univ_succ,
    Matrix.trace,Matrix.mul_apply,Matrix.transpose_apply,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul] <;> ring

theorem physical_symmetry (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (i j : Fin 4) : physicalCoeff b i j=physicalCoeff b j i := by
  unfold physicalCoeff
  rw [cofactor_symm _ _ (sourceCoeff b 0 i) _ (Z_block_skew b u hd hc hr 0),
    cofactor_symm _ _ (sourceCoeff b 1 i) _ (Z_block_skew b u hd hc hr 1)]

theorem omega_block_skew (b : GraphBase K) (g : Fin 2) :
    (block (Om b.physical) g).transpose= -block (Om b.physical) g := by
  rw [← block_transpose,PhysicalReference.omega_skew]
  rfl

theorem physical_diagonal (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (x : K) : evaluate (physicalCoeff b) x x=0 := by
  rw [evaluate_binding,cofactor_diagonal _ _ _ (omega_block_skew b 0)
    (Z_block_skew b u hd hc hr 0),
    cofactor_diagonal _ _ _ (omega_block_skew b 1) (Z_block_skew b u hd hc hr 1)]
  have hg (g : Fin 2) :
      (block (refR b x) g).transpose*block (Om b.physical) g*
        block (refR b x) g=block (Gfull b x) g := by
    unfold Gfull
    rw [block_mul _ _ (even_mul (even_transpose (reference_even b x)) (omega_even _)),
      block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  have hb : (block (refR b x) 0).det=(block (refR b x) 1).det :=
    reference_balanced b u x
  rw [hg 0,hg 1,hb,mixed_common b u hd hc hr x,sub_self]

theorem physical_factor (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0) (hr : b.r≠0)
    (x y : K) :
    evaluate (physicalCoeff b) x y=(x-y)^2*
      (physicalCoeff b 0 2+physicalCoeff b 0 3*(x+y)+physicalCoeff b 1 3*x*y) :=
  symmetric_factor _ (physical_symmetry b u hd hc hr)
    (diagonal_zero _ (physical_diagonal b u hd hc hr)) x y

end Brent.Paper2.Nonlinear.Receiving.SpectralCofactorSource
