import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Exact dual-number algebra for normalized ordered-root motion.
Root velocities and scalar inverse derivatives retain their original
definitions; no physical chart or numerical rank certificate is imported. -/
namespace Brent.Paper2.Nonlinear.OrderedRootDualAlgebra
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def rootDot (p x y : K) : K := -(1+p*x)/(x-y)
def rootJet (p x y : K) : DualNumber K := ⟨x,rootDot p x y⟩
def constantJet (x : K) : DualNumber K := ⟨x,0⟩

theorem rootDot_sum (p l m : K) (hne : l≠m) :
    rootDot p l m+rootDot p m l= -p := by
  unfold rootDot
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring

theorem rootDot_prod (p l m : K) (hne : l≠m) :
    l*rootDot p m l+m*rootDot p l m=1 := by
  unfold rootDot
  field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring

theorem rootDot_equation (p cg l m : K) (hne : l≠m)
    (hs : l+m= -cg) :
    (2*l+cg)*rootDot p l m+1+p*l=0 := by
  have hf : 2*l+cg=l-m := by linear_combination hs
  rw [hf]
  unfold rootDot
  field_simp [sub_ne_zero.mpr hne] <;> ring

theorem rootJet_sum (p cg l m : K) (hne : l≠m) (hs : l+m= -cg) :
    rootJet p l m+rootJet p m l=(⟨-cg,-p⟩ : DualNumber K) := by
  apply TrivSqZeroExt.ext
  · exact hs
  · exact rootDot_sum p l m hne

theorem rootJet_prod (p A l m : K) (hne : l≠m) (hp : l*m= -A) :
    rootJet p l m*rootJet p m l=(⟨-A,1⟩ : DualNumber K) := by
  apply TrivSqZeroExt.ext
  · exact hp
  · simpa [rootJet,DualNumber.snd_mul,smul_eq_mul,add_comm,mul_comm,mul_left_comm]
      using rootDot_prod p l m hne

/-- The inverse of a dual scalar, with the denominator derivative
retained. This uses no inverse operation on the dual-number ring. -/
def scalarJetInv (a da : K) : DualNumber K :=
  ⟨a⁻¹,-da/(a*a)⟩

theorem scalarJetInv_mul (a da : K) (ha : a≠0) :
    Mul.mul (α := DualNumber K) ⟨a,da⟩ (scalarJetInv a da)=1 := by
  apply TrivSqZeroExt.ext
  · change a*a⁻¹=1
    exact mul_inv_cancel₀ ha
  · change a*(-da/(a*a))+da*a⁻¹=0
    field_simp [ha] <;> ring

def jetFst : DualNumber K →+* K where
  toFun z := z.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem jetFst_apply (z : DualNumber K) : jetFst z=z.fst := rfl

end
end Brent.Paper2.Nonlinear.OrderedRootDualAlgebra
