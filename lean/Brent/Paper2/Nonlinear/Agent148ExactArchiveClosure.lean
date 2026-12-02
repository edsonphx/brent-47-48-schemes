import Brent.Paper2.Nonlinear.ActualDonorCancellation

/-! C195-G original archive replay: corrected donor resolvent and
coefficient extraction. Source: DPS48_nonlinear_compatibility_certificate,
proofs/cross-closure-corrected.md §1 and verify_inverse.py.

The archived text originally had the wrong signs in the inverse formula.
These identities use the actual physical X and Q, not a new fitted
pencil. The two-root coefficient comparison below is exact over K;
it never uses a modular or rational anchor to prove a generic zero.
-/
namespace Brent.Paper2.Nonlinear.Receiving.Agent148ExactArchiveClosure
open PhysicalSource ActualDonorCancellation ActualDonorDivision
open DonorDivisionActualCoefficients ActualNumerators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The corrected numerator is X-cg I-x I. The remainder is
minus Q(x) I, even away from the two graph roots. -/
theorem corrected_resolvent_product (b : GraphBase K) (x : K) :
    shift (X b) x*(X b-(cg b.physical+x) • (1 : M8)) =
      Q b-qscalar b x • (1 : M8) := by
  rw [Q,cache_eq]
  simp only [shift,qscalar,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul]
  module

/-- The unit of the fixed physical Q(-X) already implies the
one-root denominator unit at a graph root. No new anchor is used. -/
theorem graph_shift_unit (b : GraphBase K) (x : K)
    (hx : qscalar b x=0) (hq : (Q b).det≠0) :
    (shift (X b) x).det≠0 := by
  have hp := corrected_resolvent_product b x
  rw [hx,zero_smul,sub_zero] at hp
  intro hz
  apply hq
  rw [← hp,Matrix.det_mul,hz,zero_mul]

/-- Corrected inverse formula of the original donor quotient proof,
on the original graph root and with its actual physical Q(-X). -/
theorem corrected_graph_resolvent (b : GraphBase K) (x : K)
    (hx : qscalar b x=0) (hq : (Q b).det≠0) :
    inv (shift (X b) x)=
      (X b-(cg b.physical+x) • (1 : M8))*inv (Q b) := by
  have hp := corrected_resolvent_product b x
  rw [hx,zero_smul,sub_zero] at hp
  have hs := graph_shift_unit b x hx hq
  calc
    _ = inv (shift (X b) x)*(Q b*inv (Q b)) := by
      rw [inv_right _ hq,mul_one]
    _ = (inv (shift (X b) x)*shift (X b) x)*
        (X b-(cg b.physical+x) • (1 : M8))*inv (Q b) := by
      rw [← hp]
      noncomm_ring
    _ = _ := by rw [inv_left _ hs,one_mul]

/-- Multiplication of the archived affine quotient by its affine
inverse denominator, with the actual graph quadratic reduction
x²=A-cg*x. Both coefficient formulas are characteristic-zero
identities, and the matrix coefficients may be arbitrary. -/
theorem reduced_archive_product (b : GraphBase K) (x a beta : K)
    (Z0 Z1 : M8 (K:=K)) (hx : qscalar b x=0) :
    (a+beta*x) • (Z0+x • Z1) =
      (a • Z0+(b.A*beta) • Z1)+
        x • (beta • Z0+(a-cg b.physical*beta) • Z1) := by
  unfold qscalar at hx
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  linear_combination (beta*Z1 i j)*hx

/-- The two coefficients of an affine matrix expression are
determined by its values at the two distinct graph roots, not
by numerical specialization of the six base variables. -/
theorem affine_coefficients (l m : K) (hne : l≠m)
    (U W P0 P1 : M8 (K:=K))
    (hl : W-l • U=P0+l • P1)
    (hm : W-m • U=P0+m • P1) :
    U= -P1 ∧ W=P0 := by
  have hu : U= -P1 := by
    ext i j
    have el := congrFun (congrFun hl i) j
    have em := congrFun (congrFun hm i) j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,
      smul_eq_mul] at el em
    have h : (m-l)*(U i j+P1 i j)=0 := by
      linear_combination el-em
    have hz := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne.symm)
    rw [Matrix.neg_apply]
    exact eq_neg_of_add_eq_zero_left hz
  refine ⟨hu,?_⟩
  rw [hu,smul_neg,sub_neg_eq_add] at hl
  exact add_right_cancel hl

/-- Exact C195-G coefficient extraction, before cancellation of the
archive's common scalar denominator. U is the actual scaled
Q(-X)^(-1) odd donor slice and W is the actual scaled X times it.
The input consists of the exact two-root quotient identities; the
conclusion does not require a separately supplied coefficient fit. -/
theorem extract_actual_odd_coefficients (b : GraphBase K)
    (h : Fin 2) (l m scale a beta : K) (Z0 Z1 : M8 (K:=K))
    (hne : l≠m) (hl : qscalar b l=0) (hm : qscalar b m=0)
    (hq : (Q b).det≠0)
    (hL : scale • (inv (shift (X b) l)*D b.physical (oddIndex h)) =
      (a+beta*l) • (Z0+l • Z1))
    (hM : scale • (inv (shift (X b) m)*D b.physical (oddIndex h)) =
      (a+beta*m) • (Z0+m • Z1)) :
    let U := scale • (inv (Q b)*D b.physical (oddIndex h))
    let W := X b*U
    U= -(beta • Z0+(a-cg b.physical*beta) • Z1) ∧
    W=(a-cg b.physical*beta) • Z0+
        (b.A*beta-cg b.physical*(a-cg b.physical*beta)) • Z1 := by
  dsimp only
  let U := scale • (inv (Q b)*D b.physical (oddIndex h))
  let W := X b*U
  let P0 := a • Z0+(b.A*beta) • Z1
  let P1 := beta • Z0+(a-cg b.physical*beta) • Z1
  have he (x : K) (hx : qscalar b x=0)
      (hval : scale • (inv (shift (X b) x)*D b.physical (oddIndex h)) =
        (a+beta*x) • (Z0+x • Z1)) :
      (W-cg b.physical • U)-x • U=P0+x • P1 := by
    rw [corrected_graph_resolvent b x hx hq,
      reduced_archive_product b x a beta Z0 Z1 hx] at hval
    calc
      _ = scale • ((X b-(cg b.physical+x) • (1 : M8))*
          inv (Q b)*D b.physical (oddIndex h)) := by
        dsimp only [W,U]
        simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.sub_mul,
          Matrix.one_mul,smul_smul,add_smul,mul_assoc]
        module
      _ = _ := hval
  obtain ⟨hu,hw⟩ := affine_coefficients l m hne U
    (W-cg b.physical • U) P0 P1 (he l hl hL) (he m hm hM)
  change U= -P1 ∧ W=_
  refine ⟨hu,?_⟩
  calc
    W = P0+cg b.physical • U := by
      rw [← hw,sub_add_cancel]
    _ = _ := by
      rw [hu]
      dsimp only [P0,P1]
      simp only [smul_neg,smul_add,smul_smul]
      module

end
end Brent.Paper2.Nonlinear.Receiving.Agent148ExactArchiveClosure
