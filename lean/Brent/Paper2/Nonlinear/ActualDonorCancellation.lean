import Brent.Paper2.Nonlinear.ActualDonorDivision
import Brent.Paper2.Nonlinear.ActualNumerators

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

def Ba (b : GraphBase K) (h : Fin 2) : M8 :=
  fullMix b (boundaryMatrix b 0) h

def Bc (b : GraphBase K) (h : Fin 2) : M8 :=
  fullMix b (boundaryMatrix b 2) h

def E (b : GraphBase K) (h : Fin 2) : M8 :=
  fullMix b (etaMatrix b) h

def V (b : GraphBase K) (x : K) (h : Fin 2) : M8 :=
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

def tf (p : Fin 4 → K) : M2 := !![p 1,p 2;p 3,-p 1]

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

end Brent.Paper2.Nonlinear.Receiving.ActualDonorCancellation
