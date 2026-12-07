import Brent.Paper2.Nonlinear.SourceReceiverBaseline
import Brent.Paper2.Nonlinear.CommutatorIdentities

/-! Source-specific odd pencil and exact coefficient expansion.
All odd mixing coefficients here are those of Receiving.mixing,
including its actual eta slots. The common scalar denominator is
cleared before the commutator is expanded. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualNumerators
open PhysicalSource
open PhysicalReference (refR refU refJ0 refJ1)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def mixLeft (s : Source K) (l m : K) (j : Fin 4) : K :=
  let p:=mixing s.base (gauge s.base) s.eta
  (m*p 0 j+m^2*p 1 j-p 2 j)/(m-l)

def mixRight (s : Source K) (l m : K) (j : Fin 4) : K :=
  let p:=mixing s.base (gauge s.base) s.eta
  (-l*p 0 j-l^2*p 1 j+p 2 j)/(m-l)

theorem mixing_root_binding (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A) (j : Fin 4) :
    oddMix s v j=(v.a+v.b*l)*mixLeft s l m j+
      (v.a+v.b*m)*mixRight s l m j := by
  unfold oddMix mixLeft mixRight
  rw [mn_roots s v l m hs hp]
  field_simp [sub_ne_zero.mpr hne.symm] <;> ring

def oddIndex (h : Fin 2) : Fin 4 := if h=0 then 2 else 3

def oddCoefficient (s : Source K) (v : Input K) (p : Fin 4 → K) (h : Fin 2) : M8 (K:=K) :=
  p 0 • R s.base.physical (oddIndex h)+L s v*
    (if h=0 then p 1 • D s.base.physical 2+p 2 • D s.base.physical 3
     else p 3 • D s.base.physical 2-p 1 • D s.base.physical 3)

def oddAffine (s : Source K) (v : Input K) (l m : K) (h : Fin 2) : Fin 3 → M8 (K:=K) :=
  ![R s.base.physical (oddIndex h),
    oddCoefficient s v (mixLeft s l m) h,oddCoefficient s v (mixRight s l m) h]

def affine (A : Fin 3 → M8 (K:=K)) (c d : K) : M8 (K:=K) :=
  A 0+c • A 1+d • A 2

/-- Exact equality to the original nonlinear map, not just an
identification of the three formal mixing coefficients. -/
theorem odd_binding (s : Source K) (v : Input K) (l m : K)
    (hne : l≠m)
    (hs : l+m= -cg s.base.physical-v.u*(ruling s.base (gauge s.base)) 1)
    (hp : l*m=v.u*(ruling s.base (gauge s.base)) 0-s.base.A)
    (hq : qo s v≠0) (h : Fin 2) :
    qo s v • receiving s v (oddIndex h)=
      affine (oddAffine s v l m h) (v.a+v.b*l) (v.a+v.b*m) := by
  have h0 : qo s v=1+(v.a+v.b*l)*mixLeft s l m 0+
      (v.a+v.b*m)*mixRight s l m 0 := by
    rw [qo,mixing_root_binding s v l m hne hs hp 0]
    ring
  fin_cases h <;>
    simp only [oddIndex,receiving,cache_eq,show (2 : Fin 4)≠0 by decide,
      show (2 : Fin 4)≠1 by decide,show (3 : Fin 4)≠0 by decide,
      show (3 : Fin 4)≠1 by decide,show (3 : Fin 4)≠2 by decide,
      if_true,if_false,smul_add,smul_smul,mul_inv_cancel₀ hq,one_smul]
  all_goals
    simp only [affine,oddAffine,oddCoefficient,oddIndex,Fin.isValue,
      if_true,if_false,Matrix.cons_val_zero,Matrix.cons_val_succ]
    rw [h0]
    simp_rw [mixing_root_binding s v l m hne hs hp]
    simp only [Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,
      add_smul,sub_smul,smul_add,smul_sub,smul_smul,one_smul]
    module

def evenAffine (b : GraphBase K) (x : K) (right : Bool) : Fin 3 → M8 (K:=K) :=
  ![refR b x,if right then 0 else refU b x,if right then refU b x else 0]

def inverseAffine (b : GraphBase K) (x : K) (right : Bool) : Fin 3 → M8 (K:=K) :=
  ![refJ0 b x,if right then 0 else refJ1 b x,if right then refJ1 b x else 0]

def tripleCoeff (A B C : Fin 3 → M8 (K:=K)) (i j : Fin 8) :
    CubicReduction.Coeff K :=
  ⟨
    (A 0*B 0*C 1) i j+
      (A 0*B 1*C 0) i j+
      (A 1*B 0*C 0) i j,
    (A 0*B 0*C 2) i j+
      (A 0*B 2*C 0) i j+
      (A 2*B 0*C 0) i j,
    (A 0*B 1*C 1) i j+
      (A 1*B 0*C 1) i j+
      (A 1*B 1*C 0) i j,
    (A 0*B 1*C 2) i j+
      (A 0*B 2*C 1) i j+
      (A 1*B 0*C 2) i j+
      (A 1*B 2*C 0) i j+
      (A 2*B 0*C 1) i j+
      (A 2*B 1*C 0) i j,
    (A 0*B 2*C 2) i j+
      (A 2*B 0*C 2) i j+
      (A 2*B 2*C 0) i j,
    (A 1*B 1*C 1) i j,
    (A 1*B 1*C 2) i j+
      (A 1*B 2*C 1) i j+
      (A 2*B 1*C 1) i j,
    (A 1*B 2*C 2) i j+
      (A 2*B 1*C 2) i j+
      (A 2*B 2*C 1) i j,
    (A 2*B 2*C 2) i j⟩

/-- Exact trilinear expansion, in the same coefficient ordering as
CubicReduction, before any cubic subtraction or rank argument. -/
theorem triple_expand (A B C : Fin 3 → M8 (K:=K)) (c d : K) (i j : Fin 8) :
    (affine A c d*affine B c d*affine C c d) i j=
      (A 0*B 0*C 0) i j+CubicReduction.eval (tripleCoeff A B C i j) c d := by
  simp [affine,tripleCoeff,CubicReduction.eval,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,Matrix.add_apply,Matrix.smul_apply,
    smul_eq_mul] <;> ring

def commCoeff (A B C : Fin 3 → M8 (K:=K)) (i j : Fin 8) : CubicReduction.Coeff K :=
  ActualCubic.difference (tripleCoeff A B C i j) (tripleCoeff C B A i j)

theorem comm_expand (A B C : Fin 3 → M8 (K:=K)) (c d : K)
    (h0 : A 0*B 0*C 0=C 0*B 0*A 0) (i j : Fin 8) :
    (CommutatorIdentities.cross (affine A c d) (affine B c d) (affine C c d)) i j=
      CubicReduction.eval (commCoeff A B C i j) c d := by
  unfold CommutatorIdentities.cross commCoeff
  rw [Matrix.sub_apply,triple_expand,triple_expand,h0,
    ActualCubic.eval_difference]
  ring

def crossCoeff (s : Source K) (v : Input K) (l m : K) (h : Fin 2)
    (i j : Fin 8) : CubicReduction.Coeff K :=
  commCoeff (evenAffine s.base m true) (inverseAffine s.base l false)
    (oddAffine s v l m h) i j

def oddOddCoeff (s : Source K) (v : Input K) (l m : K) (i j : Fin 8) :
    CubicReduction.Coeff K :=
  commCoeff (oddAffine s v l m 0) (inverseAffine s.base l false)
    (oddAffine s v l m 1) i j

theorem actual_cross_expansion (s : Source K) (v : Input K) (l m c d : K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hR : (R s.base.physical 1).det≠0) (hO : (Om s.base.physical).det≠0)
    (hl : (refR s.base l).det≠0) (h : Fin 2) (i j : Fin 8) :
    (CommutatorIdentities.cross (affine (evenAffine s.base m true) c d)
      (affine (inverseAffine s.base l false) c d)
      (affine (oddAffine s v l m h) c d)) i j=
        CubicReduction.eval (crossCoeff s v l m h i j) c d := by
  apply comm_expand
  exact SourceReceiverBaseline.constant_cross s.base u hδ hR hO l m hl (oddIndex h)

theorem actual_odd_expansion (s : Source K) (v : Input K) (l m c d : K)
    (u : UnitOpen s.base.physical) (hδ : DonorAlgebra.delta s.base.physical≠0)
    (hR : (R s.base.physical 1).det≠0) (hO : (Om s.base.physical).det≠0)
    (hl : (refR s.base l).det≠0) (i j : Fin 8) :
    (CommutatorIdentities.odd (affine (oddAffine s v l m 0) c d)
      (affine (oddAffine s v l m 1) c d)
      (affine (inverseAffine s.base l false) c d)) i j=
        CubicReduction.eval (oddOddCoeff s v l m i j) c d := by
  apply comm_expand
  exact SourceReceiverBaseline.constant_odd s.base u hδ hR hO l hl 2 3

end Brent.Paper2.Nonlinear.Receiving.ActualNumerators
