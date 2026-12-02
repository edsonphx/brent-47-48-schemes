import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.ActualDonorUnits
import Brent.Paper2.Nonlinear.ActualNumerators
import Brent.Paper2.Nonlinear.ActualRulingRatio

/-! Donor cancellation in the actual two-root receiving chart
(C195-G, equations (2) and (3)). No coefficient fit and no sampled
vanishing is used. The affine odd numerator is expressed through
the frozen donor quotient and the same resolvents as the even pencil. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualDonorCancellation
open PhysicalSource
open ActualDonorDivision
open DonorDivisionActualCoefficients
open ActualNumerators
open scoped BigOperators

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def qscalar (b : GraphBase K) (x : K) : K :=
  x*x+cg b.physical*x-b.A

def Ba (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  fullMix b (boundaryMatrix b 0) h

def Bc (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  fullMix b (boundaryMatrix b 2) h

def E (b : GraphBase K) (h : Fin 2) : M8 (K:=K) :=
  fullMix b (etaMatrix b) h

def V (b : GraphBase K) (x : K) (h : Fin 2) : M8 (K:=K) :=
  x • E b h+Ba b h+cg b.physical • E b h-X b*E b h

/-- The actual polynomial odd donor pencil has a right quotient
by X+xI. This is the exact cancellation needed before bounding
the degree of the cross numerator. -/
theorem donor_factor (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (hl : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (x : K) (h : Fin 2) :
    shift (X b) x*V b x h=
      x • Ba b h-Bc b h+qscalar b x • E b h := by
  have hdiv : Q b*E b h=X b*Ba b h+Bc b h :=
    actual_division b u hd hl hr he h
  have hQ : X b*X b*E b h=
      X b*Ba b h+Bc b h+cg b.physical • (X b*E b h)+b.A • E b h := by
    rw [Q,cache_eq] at hdiv
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul] at hdiv
    -- Q is X²-cg X-A I, with the exact physical A.
    change X b*X b*E b h-cg b.physical • (X b*E b h)-b.A • E b h=
      X b*Ba b h+Bc b h at hdiv
    rw [← hdiv]
    abel
  unfold shift V qscalar
  simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.add_mul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,smul_smul,
    add_smul,sub_smul,← mul_assoc,hQ]
  module

def tf (p : Fin 4 → K) : M2 (K:=K) := !![p 1,p 2;p 3,-p 1]

theorem tf_fullMix (b : GraphBase K) (p : Fin 4 → K) (h : Fin 2) :
    fullMix b (tf p) h=
      if h=0 then p 1 • D b.physical 2+p 2 • D b.physical 3
      else p 3 • D b.physical 2-p 1 • D b.physical 3 := by
  fin_cases h <;> simp [fullMix,tf,sub_eq_add_neg,neg_smul]

theorem fullMix_add (b : GraphBase K) (a d : M2) (h : Fin 2) :
    fullMix b (a+d) h=fullMix b a h+fullMix b d h := by
  simp only [fullMix,Matrix.add_apply,add_smul]
  abel

theorem fullMix_sub (b : GraphBase K) (a d : M2) (h : Fin 2) :
    fullMix b (a-d) h=fullMix b a h-fullMix b d h := by
  simp only [fullMix,Matrix.sub_apply,sub_smul]
  abel

theorem fullMix_smul (b : GraphBase K) (c : K) (a : M2) (h : Fin 2) :
    fullMix b (c • a) h=c • fullMix b a h := by
  simp [fullMix,Matrix.smul_apply,smul_eq_mul,smul_add,smul_smul]

/-- All four mixing slots, including the eta correction, are taken
from the existing actual source. The denominator is the separation
of the two ordered roots. -/
theorem left_matrix (b : GraphBase K) (l m : K) :
    tf (mixLeft (EtaArchive.actualSource b) l m)=
      (m-l)⁻¹ • (m • boundaryMatrix b 0-boundaryMatrix b 2+
        qscalar b m • etaMatrix b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tf,mixLeft,EtaArchive.actualSource,mixing,xi,boundaryMatrix,
      etaMatrix,qscalar,boundaryRow,Matrix.smul_apply,smul_eq_mul,
      Matrix.add_apply,Matrix.sub_apply,div_eq_mul_inv] <;> ring

theorem right_matrix (b : GraphBase K) (l m : K) :
    tf (mixRight (EtaArchive.actualSource b) l m)=
      -(m-l)⁻¹ • (l • boundaryMatrix b 0-boundaryMatrix b 2+
        qscalar b l • etaMatrix b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tf,mixRight,EtaArchive.actualSource,mixing,xi,boundaryMatrix,
      etaMatrix,qscalar,boundaryRow,Matrix.smul_apply,smul_eq_mul,
      Matrix.add_apply,Matrix.sub_apply,div_eq_mul_inv] <;> ring

theorem multiplier_shift_left (s : Source K) (v : Input K) (l m : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    L s v*shift (X s.base) m=Q s.base*inv (shift (X s.base) l) := by
  have hSu := S_unit s v l m hS hl hm
  have hc : S s v*inv (shift (X s.base) l)=shift (X s.base) m :=
    (S_times_shift_inverse s v l m hS hl hm).1
  rw [L,cache_eq,←hc]
  rw [mul_assoc,←mul_assoc (inv (S s v)),inv_left _ hSu,one_mul]

theorem multiplier_shift_right (s : Source K) (v : Input K) (l m : K)
    (hS : S s v=shift (X s.base) l*shift (X s.base) m)
    (hl : (shift (X s.base) l).det≠0)
    (hm : (shift (X s.base) m).det≠0) :
    L s v*shift (X s.base) l=Q s.base*inv (shift (X s.base) m) := by
  have hSu := S_unit s v l m hS hl hm
  have hc : S s v*inv (shift (X s.base) m)=shift (X s.base) l :=
    (S_times_shift_inverse s v l m hS hl hm).2
  rw [L,cache_eq,←hc]
  rw [mul_assoc,←mul_assoc (inv (S s v)),inv_left _ hSu,one_mul]

/-- Actual odd donor correction in the left chart. In particular the
factor S has disappeared; only the affine donor quotient V and the
one-root resolvent remain. -/
theorem left_cancellation (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (v : Input K) (l m : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : S (EtaArchive.actualSource b) v=shift (X b) l*shift (X b) m)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0) :
    L (EtaArchive.actualSource b) v*
      fullMix b (tf (mixLeft (EtaArchive.actualSource b) l m)) h=
        (m-l)⁻¹ • (Q b*inv (shift (X b) l)*V b m h) := by
  rw [left_matrix,fullMix_smul,fullMix_add,fullMix_sub,
    fullMix_smul,fullMix_smul]
  change L (EtaArchive.actualSource b) v*
    ((m-l)⁻¹ • (m • Ba b h-Bc b h+qscalar b m • E b h))=_
  rw [← donor_factor b u hd href hr he m h,Matrix.mul_smul,
    ←mul_assoc,multiplier_shift_left _ v l m hS hl hm]

theorem right_cancellation (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (v : Input K) (l m : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : S (EtaArchive.actualSource b) v=shift (X b) l*shift (X b) m)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0) :
    L (EtaArchive.actualSource b) v*
      fullMix b (tf (mixRight (EtaArchive.actualSource b) l m)) h=
        -(m-l)⁻¹ • (Q b*inv (shift (X b) m)*V b l h) := by
  rw [right_matrix,fullMix_smul,fullMix_add,fullMix_sub,
    fullMix_smul,fullMix_smul]
  change L (EtaArchive.actualSource b) v*
    (-(m-l)⁻¹ • (l • Ba b h-Bc b h+qscalar b l • E b h))=_
  rw [← donor_factor b u hd href hr he l h,Matrix.mul_smul,
    ←mul_assoc,multiplier_shift_right _ v l m hS hl hm]


/-- The normalized donor polynomial commutes with the original donor
operator. This identity is independent of the ruling coordinates. -/
theorem Q_X_commute (b : GraphBase K) : Q b*X b=X b*Q b := by
  simp only [Q,cache_eq,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,mul_assoc]
  module

/-- The second cancellation identity of C195-I: multiply the actual
affine quotient by Q before taking any inverse or specialization.
The resulting numerator is affine in the other ruling root. -/
theorem Q_V (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0) (x : K) (h : Fin 2) :
    Q b*V b x h=
      X b*(x • Ba b h-Bc b h)+(x+cg b.physical) • Bc b h-b.A • Ba b h := by
  have hdiv : Q b*E b h=X b*Ba b h+Bc b h :=
    actual_division b u hd href hr he h
  calc
    _ = x • (Q b*E b h)+Q b*Ba b h+
        cg b.physical • (Q b*E b h)-X b*(Q b*E b h) := by
      simp only [V,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
        ← mul_assoc,Q_X_commute b]
      simp only [mul_assoc]
    _ = _ := by
      rw [hdiv]
      simp only [Q,cache_eq,Matrix.mul_add,Matrix.add_mul,
        Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,
        Matrix.one_mul,add_smul,smul_add,mul_assoc]
      module

def Ea (b : GraphBase K) : K := boundaryRow b (gauge b) 0 0
def Ec (b : GraphBase K) : K := boundaryRow b (gauge b) 2 0

theorem mixLeft_scalar (b : GraphBase K) (l m : K) :
    mixLeft (EtaArchive.actualSource b) l m 0=(m*Ea b-Ec b)/(m-l) := by
  have hz : boundaryRow b (gauge b) 1 0=0 := rfl
  simp [mixLeft,mixing,hz,Ea,Ec]

theorem Lrow_X (b : GraphBase K) (u : UnitOpen b.physical)
    (hd : (D b.physical 1).det≠0) : Lrow b 0=Lrow b 1*X b := by
  simpa only [Lrow,PhysicalReference.refR,cache_eq,zero_smul,add_zero,shift]
    using PhysicalReference.reference_linear b u hd 0

theorem Lfull_affine (b : GraphBase K) (x : K) :
    ActualAffineInverse.Lfull b x=Lrow b 0+x • Lrow b 1 := by
  simp only [ActualAffineInverse.Lfull,PhysicalReference.refR,cache_eq,
    Matrix.transpose_add,Matrix.transpose_smul,Matrix.add_mul,Matrix.smul_mul,Lrow]

/-- Weighted coefficient of the actual odd numerator, not of an
independently fitted pencil. Multiplication by the alternating
reference removes the entire remaining matrix resolvent. -/
theorem weighted_left (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (v : Input K) (l m : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : S (EtaArchive.actualSource b) v=shift (X b) l*shift (X b) m)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hne : l≠m) :
    (m-l) • (ActualAffineInverse.Lfull b l*
      oddCoefficient (EtaArchive.actualSource b) v
        (mixLeft (EtaArchive.actualSource b) l m) h)=
      (m*Ea b-Ec b) • (ActualAffineInverse.Lfull b l*
        R b.physical (oddIndex h))+
      Lrow b 0*(m • Ba b h-Bc b h)+
      Lrow b 1*((m+cg b.physical) • Bc b h-b.A • Ba b h) := by
  have hΔ : m-l≠0 := sub_ne_zero.mpr hne.symm
  have hcomm : shift (X b) l*Q b=Q b*shift (X b) l := by
    simp only [shift,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,Q_X_commute b]
  have hres : ActualAffineInverse.Lfull b l*
      (Q b*inv (shift (X b) l)*V b m h)=Lrow b 1*(Q b*V b m h) := by
    rw [ActualAffineInverse.Lfull,PhysicalReference.reference_linear b u.physical hd l]
    change (Lrow b 1*shift (X b) l)*_ = _
    calc
      _ = Lrow b 1*(shift (X b) l*Q b)*inv (shift (X b) l)*V b m h := by
        noncomm_ring
      _ = Lrow b 1*Q b*(shift (X b) l*inv (shift (X b) l))*V b m h := by
        rw [hcomm]
        noncomm_ring
      _ = _ := by rw [inv_right _ hl,mul_one,mul_assoc]
  unfold oddCoefficient
  rw [← tf_fullMix, left_cancellation b u v l m h hd href hr he hS hl hm]
  simp only [Matrix.mul_add,Matrix.mul_smul,smul_add,smul_smul,
    mixLeft_scalar]
  rw [show (m-l)*((m*Ea b-Ec b)/(m-l))=m*Ea b-Ec b by
    field_simp [hΔ],mul_inv_cancel₀ hΔ,one_smul,hres,Q_V b u hd href hr he]
  rw [Matrix.mul_sub,Matrix.mul_add,← mul_assoc (Lrow b 1) (X b),
    ← Lrow_X b u.physical hd]
  abel

def rulingD (p x : K) : K := 1+p*x
def rulingN (b : GraphBase K) (p x : K) : K := -(x+cg b.physical+b.A*p)

/-- The pole-cleared coefficient F_h(x) of C195-I, with all matrix
factors fixed by the physical source. There are no inverses in x. -/
def rulingF (b : GraphBase K) (p x : K) (h : Fin 2) : M8 (K:=K) :=
  ((p*cg b.physical+b.A*p^2-1)*Ec b) •
    ((Lrow b 0+x • Lrow b 1)*R b.physical (oddIndex h))+
  Lrow b 0*(rulingN b p x • Ba b h-rulingD p x • Bc b h)+
  Lrow b 1*((rulingN b p x+cg b.physical*rulingD p x) • Bc b h-
    (b.A*rulingD p x) • Ba b h)

/-- Exact affine degree bound needed for the pure cubic and pure
quadratic odd coefficient identities. No evaluation tests. -/
theorem rulingF_affine (b : GraphBase K) (p x : K) (h : Fin 2) :
    rulingF b p x h=rulingF b p 0 h+x • (rulingF b p 1 h-rulingF b p 0 h) := by
  simp only [rulingF,rulingN,rulingD,Matrix.mul_add,Matrix.add_mul,
    Matrix.mul_sub,Matrix.mul_smul,Matrix.smul_mul,smul_add,smul_sub,
    smul_smul,add_smul,sub_smul,zero_mul,mul_zero,add_zero,mul_one,
    zero_smul,one_smul]
  module

/-- The affine numerator is exactly e(x)L_x T_h(x) in the original
receiving map. The scalar ruling relation is the existing C190
graph identity, not an extra fitted odd coefficient. -/
theorem rulingF_binding (b : GraphBase K) (u : GraphReflection.GraphOpen b)
    (v : Input K) (p l m : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hS : S (EtaArchive.actualSource b) v=shift (X b) l*shift (X b) m)
    (hl : (shift (X b) l).det≠0) (hm : (shift (X b) m).det≠0)
    (hne : l≠m) (hp : Ea b+p*Ec b=0)
    (hmob : rulingD p l*m=rulingN b p l) :
    (rulingN b p l-l*rulingD p l) •
      (ActualAffineInverse.Lfull b l*
        oddCoefficient (EtaArchive.actualSource b) v
          (mixLeft (EtaArchive.actualSource b) l m) h)=rulingF b p l h := by
  have hs : rulingN b p l-l*rulingD p l=rulingD p l*(m-l) := by
    rw [← hmob]
    ring
  rw [hs,← smul_smul,weighted_left b u v l m h hd href hr he hS hl hm hne,
    Lfull_affine]
  have ha : rulingD p l*(m*Ea b-Ec b)=
      (p*cg b.physical+b.A*p^2-1)*Ec b := by
    rw [show Ea b= -p*Ec b by linear_combination hp]
    calc
      _ = -(rulingD p l*m)*p*Ec b-rulingD p l*Ec b := by ring
      _ = _ := by rw [hmob]; unfold rulingN rulingD; ring
  have hb : rulingD p l*(m+cg b.physical)=
      rulingN b p l+cg b.physical*rulingD p l := by
    rw [mul_add,hmob,mul_comm (rulingD p l) (cg b.physical)]
  simp only [rulingF,smul_add,smul_smul,← Matrix.mul_smul,smul_sub,ha,hb,
    hmob,mul_comm (rulingD p l) b.A]


/-- The moving roots are exchanged by the graph ruling Mobius map.
This uses the actual two coefficients of the ruling vector, not
a new independently chosen ratio. We keep u*p0 explicit because
the archived first-jet velocity is normalized by p0. -/
theorem actual_ruling_roots (b : GraphBase K) (v : Input K) (l m : K)
    (h0 : ruling b (gauge b) 0≠0)
    (hs : l+m= -cg b.physical-v.u*ruling b (gauge b) 1)
    (hp : l*m=v.u*ruling b (gauge b) 0-b.A) :
    let p := PhysicalReference.rulingRatio b
    let t := v.u*ruling b (gauge b) 0
    rulingD p l*m=rulingN b p l ∧
    rulingD p m*l=rulingN b p m ∧
    qscalar b l= -t*rulingD p l ∧
    qscalar b m= -t*rulingD p m := by
  dsimp only
  let p0 := ruling b (gauge b) 0
  let p1 := ruling b (gauge b) 1
  have hratio : PhysicalReference.rulingRatio b*p0=p1 := by
    change p1/p0*p0=p1
    exact div_mul_cancel₀ _ h0
  have hprod : l*m=v.u*p0-b.A := hp
  have hsum : l+m= -cg b.physical-v.u*p1 := hs
  refine ⟨?_,?_,?_,?_⟩
  · unfold rulingD rulingN
    linear_combination hsum+PhysicalReference.rulingRatio b*hprod+
      v.u*hratio
  · unfold rulingD rulingN
    linear_combination hsum+PhysicalReference.rulingRatio b*hprod+
      v.u*hratio
  · unfold qscalar rulingD
    linear_combination l*hsum-hprod+v.u*l*hratio
  · unfold qscalar rulingD
    linear_combination m*hsum-hprod+v.u*m*hratio

/-- The exceptional pole of the Mobius map cannot be a root
when its graph discriminant is nonzero. This is an exact unit
condition rather than an assumption that the root samples lift. -/
theorem rulingD_ne (b : GraphBase K) (p l m : K)
    (hmob : rulingD p l*m=rulingN b p l)
    (hn : p*cg b.physical+b.A*p^2-1≠0) :
    rulingD p l≠0 := by
  intro hz
  have hm := hmob
  rw [hz,zero_mul] at hm
  unfold rulingD at hz
  unfold rulingN at hm
  apply hn
  linear_combination p*hm-hz

/-- The two odd affine coefficients are exchanged by swapping the
ruling roots. Both charts use the same actual eta correction. -/
theorem mix_swap (s : Source K) (l m : K) (hne : l≠m) :
    mixLeft s m l=mixRight s l m := by
  funext j
  unfold mixLeft mixRight
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring


/-- The scalar in the actual pole-cleared coefficient is the ratio of
the original ruling vector, not an independent fitting parameter. -/
theorem actual_boundary_ratio (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hδ : DonorAlgebra.delta b.physical≠0)
    (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0) :
    Ea b+PhysicalReference.rulingRatio b*Ec b=0 := by
  have h := ActualRulingRatio.boundary_ruling b u hδ hM
  have hp : PhysicalReference.rulingRatio b*ruling b (gauge b) 0=
      ruling b (gauge b) 1 := by
    change ruling b (gauge b) 1/ruling b (gauge b) 0*
      ruling b (gauge b) 0=_
    exact div_mul_cancel₀ _ h0
  apply mul_right_cancel₀ h0
  rw [add_mul, mul_right_comm (PhysicalReference.rulingRatio b),hp,zero_mul]
  simpa only [Ea,Ec,mul_comm (ruling b (gauge b) 1)] using h

/-- At a graph root the velocity in the normalized ruling parameter
cannot vanish. The simple-root derivative coefficient is l-m,
not an independently assumed nonzero scalar. -/
theorem graph_root_velocity (b : GraphBase K) (p l m dl : K)
    (hs : l+m= -cg b.physical)
    (hne : l≠m) (hD : rulingD p l≠0)
    (hjet : (2*l+cg b.physical)*dl+rulingD p l=0) :
    dl= -rulingD p l/(l-m) ∧ dl≠0 := by
  have hd : l-m≠0 := sub_ne_zero.mpr hne
  have hfactor : 2*l+cg b.physical=l-m := by
    linear_combination hs
  rw [hfactor] at hjet
  have hv : dl= -rulingD p l/(l-m) := by
    apply (eq_div_iff hd).mpr
    linear_combination hjet
  refine ⟨hv,?_⟩
  rw [hv]
  exact div_ne_zero (neg_ne_zero.mpr hD) hd

/-- The pole-cleared identity uses the actual ruling direction and
both root equations. A single S-unit certificate suffices; the two
shift units, donor polynomial unit, scalar ratio and Möbius relation
are consequences rather than independent physical hypotheses. -/
theorem rulingF_binding_actual (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (v : Input K) (l m : K) (h : Fin 2)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hM : (ActualRulingRatio.rulingMatrix b).det≠0)
    (h0 : ruling b (gauge b) 0≠0)
    (hu : (S (EtaArchive.actualSource b) v).det≠0)
    (hne : l≠m)
    (hs : l+m= -cg b.physical-v.u*ruling b (gauge b) 1)
    (hp : l*m=v.u*ruling b (gauge b) 0-b.A) :
    let p := PhysicalReference.rulingRatio b
    (rulingN b p l-l*rulingD p l) •
      (ActualAffineInverse.Lfull b l*
        oddCoefficient (EtaArchive.actualSource b) v
          (mixLeft (EtaArchive.actualSource b) l m) h)=rulingF b p l h := by
  dsimp only
  have hS := S_factor (EtaArchive.actualSource b) v l m hs hp
  obtain ⟨hl,hm⟩ := shift_units_of_S (EtaArchive.actualSource b) v l m hS hu
  have hδ := ActualDonorUnits.delta_of_reference b.physical u.physical hd
  have hratio := actual_boundary_ratio b u hδ hM h0
  have hmob : rulingD (PhysicalReference.rulingRatio b) l*m=
      rulingN b (PhysicalReference.rulingRatio b) l :=
    (actual_ruling_roots b v l m h0 hs hp).1
  exact rulingF_binding b u v _ l m h hd href hr he hS hl hm hne hratio hmob

/-- On the graph, Q itself is the product of the two donor shifts.
This exact identity works in either root order and removes the
extra root-factorization assumption from graph cancellation. -/
theorem Q_graph_factor (b : GraphBase K) (l m : K)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A) :
    Q b=shift (X b) l*shift (X b) m := by
  rw [shift_product,hs,hp,Q,cache_eq]
  simp only [neg_smul,sub_eq_add_neg]

/-- At a graph root the original donor numerator has no eta
remainder; division is exact on the indicated open chart. -/
theorem donor_factor_graph (b : GraphBase K)
    (u : GraphReflection.GraphOpen b) (l m : K)
    (hd : (D b.physical 1).det≠0)
    (href : (Lrow b 1).det≠0) (hr : b.physical.r≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (h : Fin 2) :
    shift (X b) l*V b l h=l • Ba b h-Bc b h ∧
    shift (X b) m*V b m h=m • Ba b h-Bc b h := by
  have hl : qscalar b l=0 := by
    unfold qscalar
    linear_combination l*hs-hp
  have hm : qscalar b m=0 := by
    unfold qscalar
    linear_combination m*hs-hp
  constructor
  · simpa only [hl,zero_smul,add_zero] using donor_factor b u hd href hr he l h
  · simpa only [hm,zero_smul,add_zero] using donor_factor b u hd href hr he m h

end Brent.Paper2.Nonlinear.Receiving.ActualDonorCancellation
