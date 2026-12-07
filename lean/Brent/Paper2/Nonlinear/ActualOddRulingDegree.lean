import Brent.Paper2.Nonlinear.ActualDonorCancellation
import Brent.Paper2.Nonlinear.RulingDegree

/-! C195-I: the actual odd pure-axis coefficients have polynomial
numerators in the single ruling root. In the alternating gauge the
cubic coefficient has degree at most two and the quadratic coefficient
has degree at most four. The graph-boundary and first-jet zeros are
separate inputs to the factorization step. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddRulingDegree
open PhysicalSource ActualNumerators ActualDonorCancellation
open ActualDonorDivision ActualAffineInverse
open SourceAlternating SourceAffineBinding CubicBalance
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The common block Pfaffian and the blockwise Pfaffian adjugate,
in the actual full eight-dimensional gauge. -/
def pg (b : GraphBase K) (x : K) : K := pf (block (Gfull b x) 0)

def padj (a : M8 (K:=K)) : M8 (K:=K) :=
  fun i j => if i.val/4=j.val/4 then
    PfaffianAdjugate.adj (entries (block a (Fin.ofNat 2 (i.val/4))))
      (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val) else 0

theorem padj_even (a : M8 (K:=K)) : even (padj a) := by
  intro i j h
  simp [padj,h]

theorem padj_block (a : M8 (K:=K)) (g : Fin 2) :
    block (padj a) g=PfaffianAdjugate.adj (entries (block a g)) := by
  ext i j
  fin_cases g <;> fin_cases i <;> fin_cases j <;> rfl

theorem padj_linear (a b : M8 (K:=K)) (c : K) :
    padj (a+c • b)=padj a+c • padj b := by
  apply full_eq_of_blocks
  intro g h
  by_cases he : g=h
  · subst h
    change block (padj (a+c • b)) g=block (padj a+c • padj b) g
    rw [padj_block,block_add,block_smul,padj_block,padj_block,
      block_add,block_smul]
    exact PfaffianAdjugate.adj_add (entries (block a g)) (entries (block b g)) c
  · rw [off_zero _ (padj_even _) _ _ he,
        off_zero _ (even_add (padj_even _) (even_smul _ (padj_even _))) _ _ he]

theorem J0_even (b : GraphBase K) (x : K)
    (hR : (PhysicalReference.refR b x).det≠0) :
    even (PhysicalReference.refJ0 b x) :=
  even_inv (reference_even b x) hR

theorem J1_even (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0)
    (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) : even (PhysicalReference.refJ1 b x) := by
  rw [PhysicalReference.refJ1,cache_eq]
  exact even_mul (J0_even b x hR)
    (even_sub (even_smul _ even_one) (A_even b u x hd hR hL))

theorem full_J0 (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hR : (PhysicalReference.refR b x).det≠0) :
    pg b x • PhysicalReference.refJ0 b x=padj (Gfull b x)*Lfull b x := by
  apply full_eq_of_blocks
  intro g h
  by_cases he : g=h
  · subst h
    change block (pg b x • PhysicalReference.refJ0 b x) g=
      block (padj (Gfull b x)*Lfull b x) g
    rw [block_smul,block_mul _ _ (padj_even _),padj_block]
    have hJ := pfAdj_J0 b x hR g
    fin_cases g
    · exact hJ
    · rw [← pfG_common b u x] at hJ
      exact hJ
  · rw [off_zero _ (even_smul _ (J0_even b x hR)) _ _ he,
        off_zero _ (even_mul (padj_even _) (L_even b x)) _ _ he]

theorem full_J1 (b : GraphBase K) (u : UnitOpen b.physical) (x : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (PhysicalReference.refR b x).det≠0)
    (hL : (Lfull b x).det≠0) :
    pg b x • PhysicalReference.refJ1 b x=
      padj (PhysicalReference.weightedZ b)*Lfull b x := by
  apply full_eq_of_blocks
  intro g h
  by_cases he : g=h
  · subst h
    change block (pg b x • PhysicalReference.refJ1 b x) g=
      block (padj (PhysicalReference.weightedZ b)*Lfull b x) g
    rw [block_smul,block_mul _ _ (padj_even _),padj_block]
    have hJ := pfAdj_J1 b u x hd hc hr hR hL g
    fin_cases g
    · exact hJ
    · rw [← pfG_common b u x] at hJ
      exact hJ
  · rw [off_zero _ (even_smul _ (J1_even b u x hd hR hL)) _ _ he,
        off_zero _ (even_mul (padj_even _) (L_even b x)) _ _ he]

def T (b : GraphBase K) (v : Input K) (l m : K) (h : Fin 2) : M8 (K:=K) :=
  oddCoefficient (EtaArchive.actualSource b) v
    (mixLeft (EtaArchive.actualSource b) l m) h

def Gslice (b : GraphBase K) (x : K) (h : Fin 2) : M8 (K:=K) :=
  Lfull b x*R b.physical (oddIndex h)

def e (b : GraphBase K) (p x : K) : K := rulingN b p x-x*rulingD p x

def cubicAxis (b : GraphBase K) (v : Input K) (l m : K) : M8 (K:=K) :=
  T b v l m 0*PhysicalReference.refJ1 b l*T b v l m 1-
    T b v l m 1*PhysicalReference.refJ1 b l*T b v l m 0

def quadraticAxis (b : GraphBase K) (v : Input K) (l m : K) : M8 (K:=K) :=
  T b v l m 0*PhysicalReference.refJ0 b l*T b v l m 1+
  T b v l m 0*PhysicalReference.refJ1 b l*R b.physical 3+
  R b.physical 2*PhysicalReference.refJ1 b l*T b v l m 1-
  (T b v l m 1*PhysicalReference.refJ0 b l*T b v l m 0+
  T b v l m 1*PhysicalReference.refJ1 b l*R b.physical 2+
  R b.physical 3*PhysicalReference.refJ1 b l*T b v l m 0)

/-- These are the original pure-axis coefficients in the actual
trilinear commutator expansion, with no cubic reduction yet. -/
theorem cubicAxis_coeff (b : GraphBase K) (v : Input K) (l m : K) (i j : Fin 8) :
    cubicAxis b v l m i j=
      (oddOddCoeff (EtaArchive.actualSource b) v l m i j).ccc := by
  rfl

theorem quadraticAxis_coeff (b : GraphBase K) (v : Input K) (l m : K) (i j : Fin 8) :
    quadraticAxis b v l m i j=
      (oddOddCoeff (EtaArchive.actualSource b) v l m i j).cc := by
  simp only [quadraticAxis,oddOddCoeff,commCoeff,ActualCubic.difference,
    tripleCoeff,oddAffine,inverseAffine,T,oddIndex,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,show (1 : Fin 2)≠0 by decide,
    if_true,if_false,Matrix.add_apply,Matrix.sub_apply]
  ring

def K3 (b : GraphBase K) (p x : K) : M8 (K:=K) :=
  rulingF b p x 0*padj (PhysicalReference.weightedZ b)*rulingF b p x 1-
  rulingF b p x 1*padj (PhysicalReference.weightedZ b)*rulingF b p x 0

def K2 (b : GraphBase K) (p x : K) : M8 (K:=K) :=
  rulingF b p x 0*padj (Gfull b x)*rulingF b p x 1-
  rulingF b p x 1*padj (Gfull b x)*rulingF b p x 0+
  e b p x •
    (rulingF b p x 0*padj (PhysicalReference.weightedZ b)*Gslice b x 1+
     Gslice b x 0*padj (PhysicalReference.weightedZ b)*rulingF b p x 1-
     rulingF b p x 1*padj (PhysicalReference.weightedZ b)*Gslice b x 0-
     Gslice b x 1*padj (PhysicalReference.weightedZ b)*rulingF b p x 0)

/-- The pure cubic numerator is precisely the pole-cleared original
commutator coefficient. The only input about the mixing coefficient
is its already established source binding. -/
theorem K3_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (v : Input K) (p l m : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (PhysicalReference.refR b l).det≠0)
    (hL : (Lfull b l).det≠0)
    (hF : ∀ h : Fin 2, rulingF b p l h=e b p l • (Lfull b l*T b v l m h)) :
    K3 b p l=(e b p l ^ 2*pg b l) • (Lfull b l*cubicAxis b v l m) := by
  have hJ := full_J1 b u l hd hc hr hR hL
  have hprod (i j : Fin 2) :
      rulingF b p l i*padj (PhysicalReference.weightedZ b)*rulingF b p l j=
        (e b p l^2*pg b l) •
          (Lfull b l*(T b v l m i*PhysicalReference.refJ1 b l*T b v l m j)) := by
    rw [hF i,hF j,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_assoc (Lfull b l*T b v l m i) (padj (PhysicalReference.weightedZ b)),
      ← mul_assoc (padj (PhysicalReference.weightedZ b)) (Lfull b l),
      ← hJ,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [pow_two,mul_assoc]
  rw [K3,hprod 0 1,hprod 1 0,cubicAxis,Matrix.mul_sub,smul_sub]

/-- The analogous pure quadratic numerator: no cubic-axis zero is
assumed. This identity keeps the two mixed Pfaffian terms. -/
theorem K2_binding (b : GraphBase K) (u : UnitOpen b.physical)
    (v : Input K) (p l m : K)
    (hd : (D b.physical 1).det≠0) (hc : cgDen b.physical≠0)
    (hr : b.r≠0) (hR : (PhysicalReference.refR b l).det≠0)
    (hL : (Lfull b l).det≠0)
    (hF : ∀ h : Fin 2, rulingF b p l h=e b p l • (Lfull b l*T b v l m h)) :
    K2 b p l=(e b p l ^ 2*pg b l) • (Lfull b l*quadraticAxis b v l m) := by
  have hJ0 := full_J0 b u l hR
  have hJ1 := full_J1 b u l hd hc hr hR hL
  have h0 (i j : Fin 2) :
      rulingF b p l i*padj (Gfull b l)*rulingF b p l j=
        (e b p l^2*pg b l) •
          (Lfull b l*(T b v l m i*PhysicalReference.refJ0 b l*T b v l m j)) := by
    rw [hF i,hF j,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [mul_assoc (Lfull b l*T b v l m i) (padj (Gfull b l)),
      ← mul_assoc (padj (Gfull b l)) (Lfull b l),
      ← hJ0,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [pow_two,mul_assoc]
  have h1 (i j : Fin 2) :
      rulingF b p l i*padj (PhysicalReference.weightedZ b)*Gslice b l j=
        (e b p l*pg b l) •
          (Lfull b l*(T b v l m i*PhysicalReference.refJ1 b l*
            R b.physical (oddIndex j))) := by
    rw [hF i,Gslice,Matrix.smul_mul,Matrix.smul_mul,
      mul_assoc (Lfull b l*T b v l m i) (padj (PhysicalReference.weightedZ b)),
      ← mul_assoc (padj (PhysicalReference.weightedZ b)) (Lfull b l),
      ← hJ1,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [mul_assoc]
  have h2 (i j : Fin 2) :
      Gslice b l i*padj (PhysicalReference.weightedZ b)*rulingF b p l j=
        (e b p l*pg b l) •
          (Lfull b l*(R b.physical (oddIndex i)*PhysicalReference.refJ1 b l*
            T b v l m j)) := by
    rw [hF j,Gslice,Matrix.mul_smul,
      mul_assoc (Lfull b l*R b.physical (oddIndex i)) (padj (PhysicalReference.weightedZ b)),
      ← mul_assoc (padj (PhysicalReference.weightedZ b)) (Lfull b l),
      ← hJ1,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [mul_assoc]
  rw [K2,h0 0 1,h0 1 0,h1 0 1,h2 0 1,h1 1 0,h2 1 0]
  simp only [quadraticAxis,oddIndex,show (1 : Fin 2)≠0 by decide,if_true,if_false,
    Matrix.mul_add,Matrix.mul_sub,smul_add,smul_sub,smul_smul,pow_two,mul_assoc]
  module

-- A polynomial matrix is used to certify the degree. The argument
-- does not reconstruct coefficients by interpolating at test points.
abbrev PM := Matrix (Fin 8) (Fin 8) (Polynomial K)
def affinePoly (a d : M8 (K:=K)) : PM :=
  a.map Polynomial.C+Polynomial.X • d.map Polynomial.C

def fPoly (b : GraphBase K) (p : K) (h : Fin 2) : PM :=
  affinePoly (rulingF b p 0 h) (rulingF b p 1 h-rulingF b p 0 h)

def lPoly (b : GraphBase K) : PM := affinePoly (Lrow b 0) (Lrow b 1)
def rPoly (b : GraphBase K) : PM :=
  affinePoly (R b.physical 0) (R b.physical 1)
def gsPoly (b : GraphBase K) (h : Fin 2) : PM :=
  lPoly b*(R b.physical (oddIndex h)).map Polynomial.C

def ePoly (b : GraphBase K) (p : K) : Polynomial K :=
  -(Polynomial.X+Polynomial.C (cg b.physical+b.A*p))-
    Polynomial.X*(1+Polynomial.C p*Polynomial.X)

def padjPoly (a : PM) : PM :=
  fun i j => if i.val/4=j.val/4 then
    let k : Fin 4 → Fin 4 → Polynomial K := fun u v =>
      a (Fin.ofNat 8 (4*(i.val/4)+u.val))
        (Fin.ofNat 8 (4*(i.val/4)+v.val))
    PfaffianAdjugate.adj (![k 0 1,k 0 2,k 0 3,k 1 2,k 1 3,k 2 3])
      (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
    else 0

def k3Poly (b : GraphBase K) (p : K) : PM :=
  let Z := (padj (PhysicalReference.weightedZ b)).map Polynomial.C
  fPoly b p 0*Z*fPoly b p 1-fPoly b p 1*Z*fPoly b p 0

def k2Poly (b : GraphBase K) (p : K) : PM :=
  let Z := (padj (PhysicalReference.weightedZ b)).map Polynomial.C
  let G := padjPoly (lPoly b*rPoly b)
  fPoly b p 0*G*fPoly b p 1-fPoly b p 1*G*fPoly b p 0+
    ePoly b p •
      (fPoly b p 0*Z*gsPoly b 1+gsPoly b 0*Z*fPoly b p 1-
       fPoly b p 1*Z*gsPoly b 0-gsPoly b 1*Z*fPoly b p 0)

def evaluate (a : PM) (x : K) : M8 (K:=K) := a.map (Polynomial.evalRingHom x)

theorem eval_affinePoly (a d : M8 (K:=K)) (x : K) :
    evaluate (affinePoly a d) x=a+x • d := by
  ext i j
  simp [evaluate,affinePoly,Matrix.map_apply,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul]

theorem eval_fPoly (b : GraphBase K) (p x : K) (h : Fin 2) :
    evaluate (fPoly b p h) x=rulingF b p x h := by
  rw [fPoly,eval_affinePoly,← rulingF_affine]

theorem eval_lPoly (b : GraphBase K) (x : K) :
    evaluate (lPoly b) x=Lfull b x := by
  rw [lPoly,eval_affinePoly,Lfull_affine]

theorem eval_rPoly (b : GraphBase K) (x : K) :
    evaluate (rPoly b) x=PhysicalReference.refR b x := by
  rw [rPoly,eval_affinePoly,PhysicalReference.refR,cache_eq]

theorem eval_padjPoly (a : PM) (x : K) :
    evaluate (padjPoly a) x=padj (evaluate a x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [evaluate,padjPoly,padj,block,entries,PfaffianAdjugate.adj,
      PfaffianAdjugate.star,SkewProduct.skew,Matrix.map_apply,Fin.ofNat]

theorem eval_k3Poly (b : GraphBase K) (p x : K) :
    evaluate (k3Poly b p) x=K3 b p x := by
  simp only [k3Poly,evaluate,Matrix.map_sub,Matrix.map_mul]
  change evaluate (fPoly b p 0) x*
      evaluate ((padj (PhysicalReference.weightedZ b)).map Polynomial.C) x*
      evaluate (fPoly b p 1) x-
    evaluate (fPoly b p 1) x*
      evaluate ((padj (PhysicalReference.weightedZ b)).map Polynomial.C) x*
      evaluate (fPoly b p 0) x=_
  have hC (a : M8 (K:=K)) : evaluate (a.map Polynomial.C) x=a := by
    ext i j
    simp [evaluate,Matrix.map_apply]
  rw [eval_fPoly,eval_fPoly,hC,K3]

theorem eval_k2Poly (b : GraphBase K) (p x : K) :
    evaluate (k2Poly b p) x=K2 b p x := by
  have hC (a : M8 (K:=K)) : evaluate (a.map Polynomial.C) x=a := by
    ext i j
    simp [evaluate,Matrix.map_apply]
  have hm (a d : PM (K:=K)) : evaluate (a*d) x=evaluate a x*evaluate d x :=
    Matrix.map_mul _ _ _
  have ha (a d : PM (K:=K)) : evaluate (a+d) x=evaluate a x+evaluate d x :=
    Matrix.map_add _ _ _
  have hs (a d : PM (K:=K)) : evaluate (a-d) x=evaluate a x-evaluate d x :=
    Matrix.map_sub _ _ _
  have hsm (c : Polynomial K) (a : PM (K:=K)) :
      evaluate (c • a) x=c.eval x • evaluate a x := by
    ext i j
    simp [evaluate,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul]
  have hE : (ePoly b p).eval x=e b p x := by
    simp [ePoly,e,rulingD,rulingN]
    ring
  simp only [k2Poly,ha,hs,hm,hsm,hC,hE,eval_fPoly,eval_padjPoly,
    eval_lPoly,eval_rPoly,gsPoly,Gslice,Gfull,K2,ActualAffineInverse.Lfull]

def DegreeLE (a : PM (K:=K)) (n : Nat) : Prop :=
  ∀ i j, (a i j).natDegree≤n

theorem degree_const (a : M8 (K:=K)) : DegreeLE (a.map Polynomial.C) 0 := by
  intro i j
  simp [Matrix.map_apply]

theorem degree_add {a d : PM (K:=K)} {n : Nat}
    (ha : DegreeLE a n) (hd : DegreeLE d n) : DegreeLE (a+d) n := by
  intro i j
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (ha i j) (hd i j))

theorem degree_sub {a d : PM (K:=K)} {n : Nat}
    (ha : DegreeLE a n) (hd : DegreeLE d n) : DegreeLE (a-d) n := by
  intro i j
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le (ha i j) (hd i j))

theorem degree_smul {a : PM (K:=K)} {p : Polynomial K} {n k : Nat}
    (ha : DegreeLE a n) (hp : p.natDegree≤k) : DegreeLE (p • a) (k+n) := by
  intro i j
  change (p*a i j).natDegree≤k+n
  exact (Polynomial.natDegree_mul_le _ _).trans (Nat.add_le_add hp (ha i j))

theorem degree_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial K) (n : Nat)
    (hf : ∀ i∈s, (f i).natDegree≤n) : (∑ i∈s,f i).natDegree≤n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))))

theorem degree_mul {a d : PM (K:=K)} {n k : Nat}
    (ha : DegreeLE a n) (hd : DegreeLE d k) : DegreeLE (a*d) (n+k) := by
  intro i j
  rw [Matrix.mul_apply]
  apply degree_sum
  intro t _
  exact (Polynomial.natDegree_mul_le _ _).trans (Nat.add_le_add (ha i t) (hd t j))

theorem degree_affine (a d : M8 (K:=K)) : DegreeLE (affinePoly a d) 1 := by
  apply degree_add
  · intro i j
    exact (degree_const a i j).trans (by decide)
  · simpa using degree_smul (degree_const d) (show
      (Polynomial.X : Polynomial K).natDegree≤1 by simp)

theorem degree_padj {a : PM (K:=K)} {n : Nat} (ha : DegreeLE a n) :
    DegreeLE (padjPoly a) n := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [padjPoly,PfaffianAdjugate.adj,PfaffianAdjugate.star,SkewProduct.skew,
      Fin.ofNat,ha]

theorem degree_e (b : GraphBase K) (p : K) : (ePoly b p).natDegree≤2 := by
  unfold ePoly
  have h1 : (Polynomial.X+Polynomial.C (cg b.physical+b.A*p)).natDegree≤1 := by
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have h2 : ((1:Polynomial K)+Polynomial.C p*Polynomial.X).natDegree≤1 := by
    apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · simp
    · exact (Polynomial.natDegree_mul_le _ _).trans (by simp)
  apply (Polynomial.natDegree_sub_le _ _).trans
  apply max_le
  · simpa using h1.trans (by decide : 1≤2)
  · exact (Polynomial.natDegree_mul_le _ _).trans (by simpa using h2)

theorem degree_k3 (b : GraphBase K) (p : K) : DegreeLE (k3Poly b p) 2 := by
  unfold k3Poly fPoly
  apply degree_sub
  · exact degree_mul (degree_mul (degree_affine _ _) (degree_const _)) (degree_affine _ _)
  · exact degree_mul (degree_mul (degree_affine _ _) (degree_const _)) (degree_affine _ _)

theorem degree_k2 (b : GraphBase K) (p : K) : DegreeLE (k2Poly b p) 4 := by
  have hF (h : Fin 2) : DegreeLE (fPoly b p h) 1 := degree_affine _ _
  have hG : DegreeLE (padjPoly (lPoly b*rPoly b)) 2 :=
    degree_padj (degree_mul (degree_affine _ _) (degree_affine _ _))
  have hZ := degree_const (padj (PhysicalReference.weightedZ b))
  have hS (h : Fin 2) : DegreeLE (gsPoly b h) 1 :=
    degree_mul (degree_affine _ _) (degree_const _)
  unfold k2Poly
  apply degree_add
  · apply degree_sub
    · exact degree_mul (degree_mul (hF 0) hG) (hF 1)
    · exact degree_mul (degree_mul (hF 1) hG) (hF 0)
  · have hmid : DegreeLE
        (fPoly b p 0*(padj (PhysicalReference.weightedZ b)).map Polynomial.C*gsPoly b 1+
         gsPoly b 0*(padj (PhysicalReference.weightedZ b)).map Polynomial.C*fPoly b p 1-
         fPoly b p 1*(padj (PhysicalReference.weightedZ b)).map Polynomial.C*gsPoly b 0-
         gsPoly b 1*(padj (PhysicalReference.weightedZ b)).map Polynomial.C*fPoly b p 0) 2 := by
      apply degree_sub
      · apply degree_sub
        · apply degree_add
          · exact degree_mul (degree_mul (hF 0) hZ) (hS 1)
          · exact degree_mul (degree_mul (hS 0) hZ) (hF 1)
        · exact degree_mul (degree_mul (hF 1) hZ) (hS 0)
      · exact degree_mul (degree_mul (hS 1) hZ) (hF 0)
    exact degree_smul hmid (degree_e b p)

/-- Once the actual graph-boundary zero is supplied at the two
distinct roots, the pure cubic numerator is a common matrix times Q. -/
theorem cubic_factor (b : GraphBase K) (p a d : K)
    (hne : a≠d)
    (ha : a*a+cg b.physical*a-b.A=0)
    (hd : d*d+cg b.physical*d-b.A=0)
    (h0 : K3 b p a=0) (h1 : K3 b p d=0) :
    ∃ C : M8 (K:=K), ∀ x, K3 b p x=(x*x+cg b.physical*x-b.A) • C := by
  have he (i j : Fin 8) (x : K) :
      (k3Poly b p i j).eval x=K3 b p x i j := by
    exact congrFun (congrFun (eval_k3Poly b p x) i) j
  have hfactor (i j : Fin 8) : ∃ c : K, k3Poly b p i j=
      RulingDegree.rootPair a d*Polynomial.C c := by
    apply RulingDegree.quadratic _ a d hne (degree_k3 b p i j)
    · rw [he,h0,Matrix.zero_apply]
    · rw [he,h1,Matrix.zero_apply]
  choose C hC using hfactor
  refine ⟨C,?_⟩
  intro x
  ext i j
  rw [← he,hC,RulingDegree.graph_quadratic a d (cg b.physical) b.A hne ha hd]
  simp [Matrix.smul_apply,smul_eq_mul,pow_two]

/-- The quadratic numerator is a common matrix times Q² once both
values and both derivatives at the actual graph roots have vanished. -/
theorem quadratic_factor (b : GraphBase K) (p a d : K)
    (hne : a≠d)
    (ha : a*a+cg b.physical*a-b.A=0)
    (hd : d*d+cg b.physical*d-b.A=0)
    (h0 : K2 b p a=0) (h1 : K2 b p d=0)
    (hda : ∀ i j, (k2Poly b p i j).derivative.eval a=0)
    (hdd : ∀ i j, (k2Poly b p i j).derivative.eval d=0) :
    ∃ C : M8 (K:=K), ∀ x, K2 b p x=(x*x+cg b.physical*x-b.A)^2 • C := by
  have he (i j : Fin 8) (x : K) :
      (k2Poly b p i j).eval x=K2 b p x i j := by
    exact congrFun (congrFun (eval_k2Poly b p x) i) j
  have hfactor (i j : Fin 8) : ∃ c : K, k2Poly b p i j=
      (RulingDegree.rootPair a d)^2*Polynomial.C c := by
    apply RulingDegree.quartic _ a d hne (degree_k2 b p i j)
    · rw [he,h0,Matrix.zero_apply]
    · rw [he,h1,Matrix.zero_apply]
    · exact hda i j
    · exact hdd i j
  choose C hC using hfactor
  refine ⟨C,?_⟩
  intro x
  ext i j
  rw [← he,hC,RulingDegree.graph_quadratic a d (cg b.physical) b.A hne ha hd]
  simp [Matrix.smul_apply,smul_eq_mul,pow_two]


/-- The two root charts give exactly the two pure-axis coefficients
of a single receiving odd numerator, with the original order of
the c,d variables retained for the right coefficient operator. -/
def oddRightCoeff (b : GraphBase K) (v : Input K) (l m : K)
    (i j : Fin 8) : CubicReduction.Coeff K :=
  commCoeff (oddAffine (EtaArchive.actualSource b) v l m 0)
    (inverseAffine b m true) (oddAffine (EtaArchive.actualSource b) v l m 1) i j

theorem right_cubic_axis (b : GraphBase K) (v : Input K) (l m : K)
    (hne : l≠m) (i j : Fin 8) :
    (oddRightCoeff b v l m i j).ddd=cubicAxis b v m l i j := by
  simp only [oddRightCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
    oddAffine,inverseAffine,T,cubicAxis,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,if_true,if_false,
    Matrix.sub_apply, mix_swap _ l m hne]

theorem right_quadratic_axis (b : GraphBase K) (v : Input K) (l m : K)
    (hne : l≠m) (i j : Fin 8) :
    (oddRightCoeff b v l m i j).dd=quadraticAxis b v m l i j := by
  simp only [oddRightCoeff,commCoeff,ActualCubic.difference,tripleCoeff,
    oddAffine,inverseAffine,T,quadraticAxis,oddIndex,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,show (1 : Fin 2)≠0 by decide,
    if_true,if_false,Matrix.sub_apply,Matrix.add_apply,mix_swap _ l m hne]
  <;> ring

/-- The e-clearing scalar is D(x) times the difference of the two
roots, in both orders. -/
theorem e_root (b : GraphBase K) (p l m : K)
    (hmob : rulingD p l*m=rulingN b p l) :
    e b p l=rulingD p l*(m-l) := by
  unfold e
  rw [← hmob]
  ring

/-- The first C195-I ruling identity, in the common Pfaffian
normalization. The comparison never divides by the ruling velocity;
it is valid at the graph boundary too whenever the other units
are available. -/
theorem cubic_ruling (b : GraphBase K) (v : Input K) (p l m t : K)
    (hne : l≠m) (hdl : rulingD p l≠0) (hdm : rulingD p m≠0)
    (hml : rulingD p l*m=rulingN b p l)
    (hmm : rulingD p m*l=rulingN b p m)
    (hql : qscalar b l= -t*rulingD p l)
    (hqm : qscalar b m= -t*rulingD p m)
    (hf : ∃ C : M8 (K:=K), ∀ x, K3 b p x=qscalar b x • C)
    (hl : K3 b p l=(e b p l^2*pg b l) • (Lfull b l*cubicAxis b v l m))
    (hm : K3 b p m=(e b p m^2*pg b m) • (Lfull b m*cubicAxis b v m l)) :
    (rulingD p l*pg b l) • (Lfull b l*cubicAxis b v l m)=
      (rulingD p m*pg b m) • (Lfull b m*cubicAxis b v m l) := by
  obtain ⟨C,hC⟩ := hf
  have h1 := hC l
  have h2 := hC m
  rw [hl,hql,e_root b p l m hml] at h1
  rw [hm,hqm,e_root b p m l hmm] at h2
  ext i j
  have a := congrFun (congrFun h1 i) j
  have d := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at a d ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))
    (mul_ne_zero hdl hdm))
  linear_combination rulingD p m*a-rulingD p l*d

/-- The second C195-I ruling identity. Here the squared graph
factor Q² removes both D factors, so the weight has no D(x).
The same exact scalar comparison works for every full-matrix entry. -/
theorem quadratic_ruling (b : GraphBase K) (v : Input K) (p l m t : K)
    (hne : l≠m) (hdl : rulingD p l≠0) (hdm : rulingD p m≠0)
    (hml : rulingD p l*m=rulingN b p l)
    (hmm : rulingD p m*l=rulingN b p m)
    (hql : qscalar b l= -t*rulingD p l)
    (hqm : qscalar b m= -t*rulingD p m)
    (hf : ∃ C : M8 (K:=K), ∀ x, K2 b p x=qscalar b x^2 • C)
    (hl : K2 b p l=(e b p l^2*pg b l) • (Lfull b l*quadraticAxis b v l m))
    (hm : K2 b p m=(e b p m^2*pg b m) • (Lfull b m*quadraticAxis b v m l)) :
    pg b l • (Lfull b l*quadraticAxis b v l m)=
      pg b m • (Lfull b m*quadraticAxis b v m l) := by
  obtain ⟨C,hC⟩ := hf
  have h1 := hC l
  have h2 := hC m
  rw [hl,hql,e_root b p l m hml] at h1
  rw [hm,hqm,e_root b p m l hmm] at h2
  ext i j
  have a := congrFun (congrFun h1 i) j
  have d := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at a d ⊢
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr hne.symm))
    (mul_ne_zero (pow_ne_zero 2 hdl) (pow_ne_zero 2 hdm)))
  linear_combination (rulingD p m)^2*a-(rulingD p l)^2*d

/-- Pfaffian weight equals the determinant weight of the archived
operator times the fixed alternating form's Pfaffian, in each
actual physical block. -/
theorem pg_det (b : GraphBase K) (u : UnitOpen b.physical)
    (x : K) (g : Fin 2) :
    pg b x=(block (PhysicalReference.refR b x) g).det*
      pf (block (Om b.physical) g) := by
  have hpg : pg b x=pf (block (Gfull b x) g) := by
    fin_cases g
    · rfl
    · exact pfG_common b u x
  rw [hpg,Gfull,block_mul _ _
    (even_mul (even_transpose (reference_even b x)) (omega_even _)),
    block_mul _ _ (even_transpose (reference_even b x)),block_transpose]
  let O := block (Om b.physical) g
  let A := block (PhysicalReference.refR b x) g
  have hO : O.transpose= -O := by
    dsimp [O]
    rw [← block_transpose,PhysicalReference.omega_skew]
    rfl
  change pf (A.transpose*O*A)=A.det*pf O
  calc
    _ = pf (A.transpose*SkewProduct.skew (entries O)*A) := by
      rw [← skew_of_transpose O hO]
    _ = _ := pf_congruence A (entries O)

theorem block_pf_ne (b : GraphBase K) (hOm : (Om b.physical).det≠0)
    (g : Fin 2) : pf (block (Om b.physical) g)≠0 := by
  let O := block (Om b.physical) g
  have hO : O.transpose= -O := by
    dsimp [O]
    rw [← block_transpose,PhysicalReference.omega_skew]
    rfl
  have hdet := congrArg Matrix.det
    (block_right_inv (Om b.physical) (omega_even _) hOm g)
  rw [Matrix.det_mul,Matrix.det_one] at hdet
  have hpf : O.det=pf O*pf O := by
    rw [← SmallDet.det4_eq]
    have h := SkewProduct.pfaffian_square (entries O)
    rwa [← skew_of_transpose O hO] at h
  change O.det*(block (inv (Om b.physical)) g).det=1 at hdet
  rw [hpf] at hdet
  intro hz
  rw [hz,zero_mul,zero_mul] at hdet
  exact zero_ne_one hdet

/-- Convert the common Pfaffian cubic relation to the exact row
weights D(x)*det(R_x)*L_x of the 448-column odd operator. -/
theorem cubic_ruling_block (b : GraphBase K) (u : UnitOpen b.physical)
    (v : Input K) (p l m : K) (hOm : (Om b.physical).det≠0)
    (hr : (rulingD p l*pg b l) • (Lfull b l*cubicAxis b v l m)=
      (rulingD p m*pg b m) • (Lfull b m*cubicAxis b v m l))
    (g : Fin 2) :
    (rulingD p l*(block (PhysicalReference.refR b l) g).det) •
      (block (Lfull b l) g*block (cubicAxis b v l m) g)=
    (rulingD p m*(block (PhysicalReference.refR b m) g).det) •
      (block (Lfull b m) g*block (cubicAxis b v m l) g) := by
  have h := congrArg (fun M : M8 => block M g) hr
  rw [block_smul,block_smul,block_mul _ _ (L_even b l),
    block_mul _ _ (L_even b m),pg_det b u l g,pg_det b u m g] at h
  ext i j
  have hh := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hh ⊢
  apply mul_left_cancel₀ (block_pf_ne b hOm g)
  linear_combination hh

/-- The same conversion for the quadratic row weights, with no
factor D(x). -/
theorem quadratic_ruling_block (b : GraphBase K) (u : UnitOpen b.physical)
    (v : Input K) (l m : K) (hOm : (Om b.physical).det≠0)
    (hr : pg b l • (Lfull b l*quadraticAxis b v l m)=
      pg b m • (Lfull b m*quadraticAxis b v m l))
    (g : Fin 2) :
    (block (PhysicalReference.refR b l) g).det •
      (block (Lfull b l) g*block (quadraticAxis b v l m) g)=
    (block (PhysicalReference.refR b m) g).det •
      (block (Lfull b m) g*block (quadraticAxis b v m l) g) := by
  have h := congrArg (fun M : M8 => block M g) hr
  rw [block_smul,block_smul,block_mul _ _ (L_even b l),
    block_mul _ _ (L_even b m),pg_det b u l g,pg_det b u m g] at h
  ext i j
  have hh := congrFun (congrFun h i) j
  simp only [Matrix.smul_apply,smul_eq_mul] at hh ⊢
  apply mul_left_cancel₀ (block_pf_ne b hOm g)
  linear_combination hh

end
end Brent.Paper2.Nonlinear.Receiving.ActualOddRulingDegree
