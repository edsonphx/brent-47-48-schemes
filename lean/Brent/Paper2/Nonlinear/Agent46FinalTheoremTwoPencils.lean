import Brent.Paper2.Nonlinear.ActualGenericCrossClosure
import Brent.Paper2.Nonlinear.CrossCommonPivotSwap

/-! A two-pencil cancellation removes the second odd cross family from
the direct marked-dimension dependency. The two weighted odd equations
are used at distinct roots; no invertibility of the odd slices is needed. -/
namespace Brent.Paper2.Nonlinear.Agent46FinalTheorem
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils Agent33MarkedDescentChart
open Agent33MarkedDescentFinal
open Residual Receiving PhysicalReference
open Receiving.ActualCrossQuotient
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _

/-- The other pencil is a unit by the SAME marked norm certificate. -/
theorem Hm_nonzero : Hm.det≠0 := by
  have hn : (normMatrix.map inclusion).det≠0 := by
    rw [← determinant_map]
    intro hz
    exact norm_nonzero (inclusion_injective (by simpa using hz))
  rw [norm_factor,Matrix.det_mul] at hn
  have hm : (A+emm • (1 : M)).det≠0 := by
    intro hz
    rw [hz,mul_zero] at hn
    exact hn rfl
  have he : (A+emm • (1 : M))*Iref=Hm := by
    rw [A_binding,Matrix.add_mul,Matrix.smul_mul,one_mul,mul_assoc,
      show Fref*Iref=1 from inv_left _ Iref_nonzero,mul_one]
    exact even_binding.2
  rw [← he,Matrix.det_mul]
  exact mul_ne_zero hm Iref_nonzero

/-- The right affine scalar is nonzero: exclude its spurious zero
using the actual half-block trace, just as for the left pencil. -/
theorem qm_nonzero : qm≠0 := by
  let R := refR extBase emm
  let U := refU extBase emm
  let RI := refJ0 extBase emm
  let B := refA extBase emm
  let s := refS extBase emm
  let c := chartRight
  have hH : Hm=R+c • U := by
    simp [Hm,liftAffine,ActualNumerators.evenAffine,R,U,c,refR_map,refU_map,
      generic_base_binding,generic_second_binding]
  have hJ : Jm=RI+c • (RI*(s • (1 : M)-B)) := by
    simp [Jm,liftAffine,ActualNumerators.inverseAffine,RI,s,B,c,
      refJ0_map,refJ1_map,generic_base_binding,generic_second_binding,refJ1,cache_eq]
  have hRI : R*RI=1 := PhysicalReference.reference_inverse extBase emm reference_right
  have hIR : RI*R=1 := PhysicalReference.reference_inverse_left extBase emm reference_right
  have hBR : B*R=U := by
    change refA extBase emm * R=U
    rw [refA,cache_eq]
    change (U*RI)*R=U
    rw [mul_assoc,hIR,mul_one]
  intro hz
  have hzero : Hm*Jm=0 := by rw [inverse_right.1,hz,zero_smul]
  have hJzero : Jm=0 := by
    have he := congrArg (fun T : M => inv Hm*T) hzero
    simpa only [← mul_assoc,inv_left _ Hm_nonzero,one_mul,mul_zero] using he
  have he : (1 : M)+c • (s • (1 : M)-B)=0 := by
    have he := congrArg (fun T : M => R*T) hJzero
    rw [hJ,Matrix.mul_add,Matrix.mul_smul,← mul_assoc R RI,hRI,one_mul,mul_zero] at he
    exact he
  have hs : (∑ i : Fin 4,B (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))=2*s := by
    unfold s refS B
    ring
  have ht := congrArg (fun T : M => ∑ i : Fin 4,
      T (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val)) he
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.one_apply_eq,Matrix.zero_apply,mul_one,Finset.sum_add_distrib,
    Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,hs] at ht
  have hc : 2+c*s=0 := by linear_combination ht/2
  have hzH : (1 : M)+c • B=0 := by
    have hscalar : ((2+c*s) • (1 : M))=0 := by rw [hc,zero_smul]
    calc
      _ = (2+c*s) • (1 : M)-((1 : M)+c • (s • (1 : M)-B)) := by module
      _ = 0 := by rw [hscalar,he,sub_zero]
  have hh : Hm=0 := by
    calc
      Hm = ((1 : M)+c • B)*R := by rw [hH,Matrix.add_mul,one_mul,Matrix.smul_mul,hBR]
      _ = 0 := by rw [hzH,zero_mul]
  exact Hm_nonzero (by rw [hh,Matrix.det_zero])

/-- A single cross equation with a shifted pencil suffices to
establish commutation with the unshifted pencil. -/
theorem single_cross (W H J B : M) (q t : Extension)
    (hq : q≠0) (ht : t≠0) (hH : H=W+t • (1 : M))
    (hWJ : W*J=q • (1 : M)) (hJW : J*W=q • (1 : M))
    (h : CommutatorIdentities.cross H J B=0) : Commute W B := by
  have hL : H*J=q • (1 : M)+t • J := by
    rw [hH,Matrix.add_mul,Matrix.smul_mul,one_mul,hWJ]
  have hR : J*H=q • (1 : M)+t • J := by
    rw [hH,Matrix.mul_add,Matrix.mul_smul,mul_one,hJW]
  have he : H*J*B=B*J*H := sub_eq_zero.mp h
  rw [hL,mul_assoc B J H,hR] at he
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    one_mul,mul_one] at he
  have hj : J*B=B*J := cancel_scalar t ht _ _ (add_left_cancel he)
  show W*B=B*W
  apply cancel_scalar q hq
  calc
    q • (W*B) = W*(B*J)*W := by
      rw [mul_assoc W (B*J) W,mul_assoc B J W,hJW,
        Matrix.mul_smul,mul_one,Matrix.mul_smul]
    _ = W*(J*B)*W := by rw [hj]
    _ = q • (B*W) := by
      rw [← mul_assoc W J B,hWJ,Matrix.smul_mul,one_mul,Matrix.smul_mul]

/-- Sandwich the odd equation by W. No cancellation of B or C
is involved, so singular odd slices are allowed. -/
theorem weighted_transport (W J B C : M) (q : Extension)
    (hq : q≠0) (hWJ : W*J=q • (1 : M)) (hJW : J*W=q • (1 : M))
    (hWB : Commute W B) (h : B*J*C=C*J*B) :
    B*C*W=W*C*B := by
  have hl : W*(B*J*C)*W=q • (B*C*W) := by
    calc
      _ = (W*B)*J*C*W := by noncomm_ring
      _ = (B*W)*J*C*W := by rw [hWB.eq]
      _ = B*(W*J)*C*W := by noncomm_ring
      _ = _ := by rw [hWJ,Matrix.mul_smul,mul_one,Matrix.smul_mul,Matrix.smul_mul]
  have hr : W*(C*J*B)*W=q • (W*C*B) := by
    calc
      _ = W*C*J*(B*W) := by noncomm_ring
      _ = W*C*J*(W*B) := by rw [hWB.eq]
      _ = W*C*(J*W)*B := by noncomm_ring
      _ = _ := by rw [hJW,Matrix.mul_smul,mul_one,Matrix.smul_mul]
  apply cancel_scalar q hq
  rw [← hl,← hr,h]

/-- NEW: two distinct pencils convert two weighted odd equations
into the ordinary odd commutator with just ONE cross family. -/
theorem odd_of_two_pencils (W H J K B C : M) (q r t : Extension)
    (hq : q≠0) (hr : r≠0) (ht : t≠0)
    (hH : H=W+t • (1 : M))
    (hWJ : W*J=q • (1 : M)) (hJW : J*W=q • (1 : M))
    (hHK : H*K=r • (1 : M)) (hKH : K*H=r • (1 : M))
    (hWB : Commute W B)
    (hl : B*J*C=C*J*B) (hm : B*K*C=C*K*B) : Commute B C := by
  have hHB : Commute H B := by
    show H*B=B*H
    rw [hH,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,hWB.eq]
  have h0 := weighted_transport W J B C q hq hWJ hJW hWB hl
  have h1 := weighted_transport H K B C r hr hHK hKH hHB hm
  simp only [hH,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_one,Matrix.one_mul] at h1
  rw [h0] at h1
  exact cancel_scalar t ht _ _ (add_left_cancel h1)

end
end Brent.Paper2.Nonlinear.Agent46FinalTheorem
