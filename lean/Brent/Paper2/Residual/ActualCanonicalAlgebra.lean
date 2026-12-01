import Brent.Paper2.Residual.ActualTargetWordAlgebra

/-! The lower, H, and four alternate canonical pencils. The exact
word coefficients are those already certified in the respective
canonical target modules. All denominator exclusions below are
transported from their actual rational marks. -/
namespace Brent.Paper2.Residual.ActualCanonicalAlgebra
open scoped BigOperators
open Nonlinear RegularAt
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (referenceBase reference_marked ne_of_regular)
open ActualGroupReferences (M)
open ActualTargetWordAlgebra
open RationalAnchor (I)
noncomputable section

local notation "β" => referenceBase
local notation "β₀" => Receiving.anchorBase
local notation "CT" => Spectral.CanonicalTargets
local notation "LT" => Spectral.LowerCanonicalTarget

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.div
    | decide))

theorem canonical_regular (g : Fin 5) (h : Fin 4) :
    MatAt ctx (CT.target β.A β.T β.s β.r g h)
      (CT.target β₀.A β₀.T β₀.s β₀.r g h) := by
  have hA := reference_marked.A
  have hT := reference_marked.T
  have hs := reference_marked.s
  have hr := reference_marked.r
  intro i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [CT.target,CT.alternate,CT.allSlices,CT.colOrder,CT.H,CT.E,CT.base,
      PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
      PhysicalSource.flip,PhysicalSource.flipT,PhysicalSource.oddSign,
      PhysicalSource.columnSign,Matrix.add_apply,Matrix.sub_apply,Fin.ofNat] <;> reg

theorem canonical_open (g : Fin 5) :
    CT.unitOpen β.A β.T β.s β.r g := by
  intro e
  rw [SmallDet.det4_eq]
  have hr : MatAt ctx
      (CT.gradeBlock (CT.target β.A β.T β.s β.r g 0) e)
      (CT.gradeBlock (CT.target β₀.A β₀.T β₀.s β₀.r g 0) e) :=
    fun i j => canonical_regular g 0 _ _
  exact (Matrix.isUnit_iff_isUnit_det.mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx hr (by
      fin_cases g <;> fin_cases e <;> decide))).ne_zero

theorem canonical_denom (g : Fin 5) : CT.denom β.A β.T β.s β.r g≠0 := by
  have hA := reference_marked.A
  have hT := reference_marked.T
  have hs := reference_marked.s
  have hr := reference_marked.r
  have h : At ctx (CT.denom β.A β.T β.s β.r g)
      (CT.denom β₀.A β₀.T β₀.s β₀.r g) := by
    fin_cases g <;> simp [CT.denom] <;> reg
  exact ne_of_regular h (by fin_cases g <;> decide)

theorem canonical_ref_even (g : Fin 5) (i j : I)
    (h : i.val/4≠j.val/4) :
    CT.target β.A β.T β.s β.r g 0 i j=0 := by
  fin_cases g <;> fin_cases i <;> fin_cases j <;>
    norm_num [CT.target,CT.alternate,CT.allSlices,CT.colOrder,CT.H,CT.E,
      Matrix.add_apply,Matrix.sub_apply,Fin.ofNat] at h ⊢

theorem canonical_inverse (g : Fin 5) :
    CT.evenInverse (CT.target β.A β.T β.s β.r g 0)*
      CT.target β.A β.T β.s β.r g 0=1 := by
  let T := CT.target β.A β.T β.s β.r g 0
  have h₀ := CT.inverseBlock_left (CT.gradeBlock T 0) (canonical_open g 0)
  have h₁ := CT.inverseBlock_left (CT.gradeBlock T 1) (canonical_open g 1)
  ext i j
  have he₀ := congrFun (congrFun h₀ (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  have he₁ := congrFun (congrFun h₁ (Fin.ofNat 4 i.val)) (Fin.ofNat 4 j.val)
  fin_cases i <;> fin_cases j <;>
    norm_num [CT.evenInverse,CT.gradeBlock,Matrix.mul_apply,Matrix.one_apply,
      Fin.sum_univ_succ,Fin.ofNat,canonical_ref_even g] at he₀ he₁ ⊢ <;>
    first | exact he₀ | exact he₁ | rfl

def canonicalQ (g : Fin 5) : Fin 4 → M K :=
  standard (CT.normalized β.A β.T β.s β.r g 0)
    (CT.normalized β.A β.T β.s β.r g 1)
    (CT.normalized β.A β.T β.s β.r g 2)

theorem canonical_good (g : Fin 5) : Good (canonicalQ g) := by
  let a := CT.normalized β.A β.T β.s β.r g 0
  let b := CT.normalized β.A β.T β.s β.r g 1
  let c := CT.normalized β.A β.T β.s β.r g 2
  let B := CT.baseWord β.A β.T β.s β.r g
  have hc := CT.commutation β.A β.T β.s β.r g (canonical_open g)
  have hw (i : Fin 3) : CT.extraWord β.A β.T β.s β.r g i∈span3 B :=
    ⟨fun j => CT.relation β.A β.T β.s β.r g j i/CT.denom β.A β.T β.s β.r g,
      CT.word_span β.A β.T β.s β.r g (canonical_open g) (canonical_denom g) i⟩
  exact of_words a b c B (hc 0 1) (hc 0 2) (hc 1 2)
    (mem_basis B 0) (mem_basis B 1) (hw 2) (hw 1) (hw 0) (mem_basis B 2)

theorem canonical_raw (g : Fin 5) (k : Fin 4) :
    CT.target β.A β.T β.s β.r g k=
      canonicalQ g k*CT.target β.A β.T β.s β.r g 0 := by
  fin_cases k
  · simp [canonicalQ,standard]
  all_goals
    simp only [canonicalQ,standard,CT.normalized,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const]
    rw [mul_assoc,canonical_inverse,mul_one]

theorem lower_reference (i : Fin 4) : LT.reference β.A β.T β.c i≠0 := by
  have hA := reference_marked.A
  have hT := reference_marked.T
  have hc := RelativeGraphSource.c_regular β reference_marked
  have h : At ctx (LT.reference β.A β.T β.c i)
      (LT.reference β₀.A β₀.T β₀.c i) := by
    fin_cases i <;> simp [LT.reference,OriginalTotal.lowerRow] <;> reg
  exact ne_of_regular h (by fin_cases i <;> decide)

theorem lower_denom : LT.den β.A β.T≠0 := by
  have hA := reference_marked.A
  have hT := reference_marked.T
  have h : At ctx (LT.den β.A β.T) (LT.den β₀.A β₀.T) := by
    unfold LT.den
    reg
  exact ne_of_regular h (by decide)

def lowerQ : Fin 4 → M K :=
  standard (LT.normalized β.A β.T β.c 0) (LT.normalized β.A β.T β.c 1)
    (LT.normalized β.A β.T β.c 2)

def lowerRef : M K :=
  OriginalTotal.lower β.A β.T β.c 0+OriginalTotal.lower β.A β.T β.c 1

theorem lower_good : Good lowerQ := by
  let a := LT.normalized β.A β.T β.c 0
  let b := LT.normalized β.A β.T β.c 1
  let c := LT.normalized β.A β.T β.c 2
  let B : Fin 3 → M K := ![1,a,c*c]
  have hA := (ActualDonorWordSpan.unitOpen β reference_marked).A1
  have hk := (ActualDonorWordSpan.unitOpen β reference_marked).k
  have hc := ne_of_regular (RelativeGraphSource.c_regular β reference_marked) (by decide)
  have h (i : Fin 3) : (![b*c,b*b,a*a] : Fin 3 → M K) i∈span3 B :=
    ⟨fun j => LT.relation β.A β.T j i,
      LT.matrix_words β.A β.T β.c hA hk hc lower_denom lower_reference i⟩
  exact of_words a b c B (LT.normalized_commute _ _ _ 0 1)
    (LT.normalized_commute _ _ _ 0 2) (LT.normalized_commute _ _ _ 1 2)
    (mem_basis B 0) (mem_basis B 1) (h 2) (h 1) (h 0) (mem_basis B 2)

def lowerMix : Matrix (Fin 4) (Fin 4) K :=
  !![1,-1,0,0;0,1,0,0;0,0,1,0;0,0,0,1]

theorem lowerMix_grade (i j : Fin 4) (h : i.val/2≠j.val/2) :
    lowerMix i j=0 := by fin_cases i <;> fin_cases j <;> norm_num [lowerMix] at h ⊢

theorem lower_raw (k : Fin 4) :
    OriginalTotal.lower β.A β.T β.c k=mix lowerMix lowerQ k*lowerRef := by
  let Z := LT.pattern false (fun i => (LT.reference β.A β.T β.c i)⁻¹)
  have hR : lowerRef*Z=1 := LT.reference_inverse _ _ _ lower_reference
  have hL : Z*lowerRef=1 := Matrix.mul_eq_one_comm.mp hR
  have h (i : Fin 3) : lowerQ i.succ*lowerRef=
      OriginalTotal.lower β.A β.T β.c i.succ := by
    change LT.normalized β.A β.T β.c i*lowerRef=_
    rw [← LT.normalized_binding,← mul_assoc,Matrix.mul_assoc,hL,mul_one]
  fin_cases k <;>
    simp [mix,lowerMix,Fin.sum_univ_succ,lowerQ,standard,Matrix.add_mul,
      Matrix.sub_mul,Matrix.smul_mul,lowerRef,← h 0,← h 1,← h 2] <;>
    abel

end
end Brent.Paper2.Residual.ActualCanonicalAlgebra
