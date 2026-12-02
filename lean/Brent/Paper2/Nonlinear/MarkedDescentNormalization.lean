import Brent.Paper2.Nonlinear.MarkedDescentChart
import Brent.Paper2.Nonlinear.AffineInverseScalarNonvanishing

/-! Matrix normalization and commutator descent, independent of the final dimension transfer. The chart unit is certified through a
symmetric polynomial in the ORIGINAL normalized receiving matrix.
It is not asserted merely because the generic reference is a unit. -/
namespace Brent.Paper2.Nonlinear.MarkedDescentFinal
open MarkedDescentRoots MarkedDescentField
open MarkedDescentNaturality MarkedDescentPencils
open MarkedDescentChart
open Residual Receiving
open RelativeReceivingRoot (actualSource actualInput)
open RelativeSourceSubstitution (ctx)
open RelativeGraphSource (movingBase ne_of_regular)
open ActualReceiverRemainder (value iRef iRef_nonzero)
open PhysicalReference
open Receiving.ActualCrossQuotient
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

abbrev FM := Matrix (Fin 8) (Fin 8) FormalField
abbrev RM := Matrix (Fin 8) (Fin 8) Rat

def Z : FM := value 0*inv iRef
def Z0 : RM := receiving anchorSource anchorInput 0*inv (receiving anchorSource anchorInput 1)
def sum0 : Rat := -PhysicalSource.cg anchorBase.physical-anchorInput.u*ruling anchorBase (gauge anchorBase) 1
def prod0 : Rat := anchorInput.u*ruling anchorBase (gauge anchorBase) 0-anchorBase.A
def normMatrix : FM := Z*Z+rootSum • Z+rootProduct • (1 : FM)
def normMatrix0 : RM := Z0*Z0+sum0 • Z0+prod0 • (1 : RM)

theorem anchorRef_nonzero : (receiving anchorSource anchorInput 1).det≠0 :=
  RelativeCommuteTransport.old_anchor_nonzero 0

theorem Z_regular : RegularAt.MatAt ctx Z Z0 :=
  RegularAt.matrix_mul ctx (RelativeAggregateRegular.receiving_regular 0)
    (RegularAt.matrix_inv ctx (RelativeAggregateRegular.receiving_regular 1) anchorRef_nonzero)

theorem sum_at : RegularAt.At ctx rootSum sum0 :=
  RegularAt.sub ctx (RegularAt.neg ctx RelativeMovingRegular.cg_regular)
    (RegularAt.mul ctx RelativeReceivingRoot.U_regular (RelativeReceivingRoot.ruling_regular 1))
theorem prod_at : RegularAt.At ctx rootProduct prod0 :=
  RegularAt.sub ctx
    (RegularAt.mul ctx RelativeReceivingRoot.U_regular (RelativeReceivingRoot.ruling_regular 0))
    RelativeMovingRegular.A_regular

theorem norm_regular : RegularAt.MatAt ctx normMatrix normMatrix0 :=
  RegularAt.matrix_add ctx
    (RegularAt.matrix_add ctx (RegularAt.matrix_mul ctx Z_regular Z_regular)
      (RegularAt.matrix_smul ctx sum_at Z_regular))
    (RegularAt.matrix_smul ctx prod_at (RegularAt.matrix_one ctx))

/-- Independent rational anchor determinant, not a generic sample.
The two diagonal blocks also have nonzero residue 2887 mod 3943. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem norm_anchor_nonzero : normMatrix0.det≠0 := by
  unfold normMatrix0 sum0 prod0
  rw [anchor_ruling,anchor_ruling,anchor_cg]
  decide +kernel

theorem norm_nonzero : normMatrix.det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det normMatrix).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx norm_regular norm_anchor_nonzero)).ne_zero

def A : M := Z.map inclusion
def Iref : M := V 1
def Fref : M := inv Iref

theorem Iref_nonzero : Iref.det≠0 := by
  change (iRef.map inclusion).det≠0
  rw [← determinant_map]
  intro hz
  exact iRef_nonzero (inclusion_injective (by simpa using hz))
theorem A_binding : A=V 0*Fref := by
  simp [A,Z,Iref,Fref,V,iRef,ActualReceiverRemainder.value,Matrix.map_mul]

theorem norm_factor :
    normMatrix.map inclusion=(A+ell • (1 : M))*(A+emm • (1 : M)) := by
  simp only [normMatrix,add_map,Matrix.map_mul,smul_map,Matrix.map_one,← A]
  rw [← root_sum,← root_product]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_smul,add_smul]
  abel

theorem Aell_nonzero : (A+ell • (1 : M)).det≠0 := by
  have h : (normMatrix.map inclusion).det≠0 := by
    rw [← determinant_map]
    intro hz
    exact norm_nonzero (inclusion_injective (by simpa using hz))
  rw [norm_factor,Matrix.det_mul] at h
  intro hz
  rw [hz,zero_mul] at h
  exact h rfl
theorem Hl_nonzero : Hl.det≠0 := by
  have h : (A+ell • (1 : M))*Iref=Hl := by
    rw [A_binding,Matrix.add_mul,Matrix.smul_mul,one_mul,mul_assoc,
      show Fref*Iref=1 from inv_left _ Iref_nonzero,mul_one]
    exact even_binding.1
  rw [← h,Matrix.det_mul]
  exact mul_ne_zero Aell_nonzero Iref_nonzero

/-- A zero affine inverse numerator cannot occur at an invertible
reference pencil: the half-block trace defining s rules out the
spurious scalar root of the quadratic identity. -/
theorem ql_nonzero : ql≠0 := by
  let R := refR extBase ell
  let U := refU extBase ell
  let RI := refJ0 extBase ell
  let B := refA extBase ell
  let s := refS extBase ell
  let c := chartLeft
  have hH : Hl=R+c • U := by
    simp [Hl,liftAffine,ActualNumerators.evenAffine,R,U,c,refR_map,refU_map,
      generic_base_binding,generic_first_binding]
  have hJ : Jl=RI+c • (RI*(s • (1 : M)-B)) := by
    simp [Jl,liftAffine,ActualNumerators.inverseAffine,RI,s,B,c,
      refJ0_map,refJ1_map,generic_base_binding,generic_first_binding,refJ1,cache_eq]
  have hRI : R*RI=1 := PhysicalReference.reference_inverse extBase ell reference_left
  have hIR : RI*R=1 := PhysicalReference.reference_inverse_left extBase ell reference_left
  have hBR : B*R=U := by
    change refA extBase ell * R=U
    rw [refA,cache_eq]
    change (U*RI)*R=U
    rw [mul_assoc,hIR,mul_one]
  have hs : (∑ i : Fin 4, B (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))=2*s := by
    unfold s refS B
    ring
  apply AffineInverseScalarNonvanishing.scalar_nonzero_of_partial_trace
    R RI B Hl Jl ql c s (fun i => Fin.ofNat 8 i.val) two_ne_zero
    ?_ ?_ hRI inverse_left.1 Hl_nonzero hs
  · rw [Matrix.add_mul,one_mul,Matrix.smul_mul,hBR]
    exact hH
  · rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul]
    exact hJ

theorem cancel_scalar (q : Extension) (hq : q≠0) (B C : M)
    (h : q • B=q • C) : B=C := by
  ext i j
  apply mul_left_cancel₀ hq
  exact congrFun (congrFun h i) j

/-- Cancel the original pencil scalars in a single cross equation.
The auxiliary inverse and physical pencil both commute with the same numerator. -/
theorem cross_normalization (W H J N : M) (q t : Extension)
    (hq : q≠0) (ht : t≠0)
    (hH : H=W+t • (1 : M))
    (hWJ : W*J=q • (1 : M)) (hJW : J*W=q • (1 : M))
    (hc : CommutatorIdentities.cross H J N=0) :
    Commute J N ∧ Commute W N := by
  have jcomm (N : M) (h : CommutatorIdentities.cross H J N=0) : Commute J N := by
    have he : H*J*N=N*J*H := sub_eq_zero.mp h
    have hL : H*J=q • (1:M)+t • J := by
      rw [hH,Matrix.add_mul,Matrix.smul_mul,one_mul,hWJ]
    have hR : J*H=q • (1:M)+t • J := by
      rw [hH,Matrix.mul_add,Matrix.mul_smul,mul_one,hJW]
    rw [hL,mul_assoc N J H,hR] at he
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one] at he
    exact cancel_scalar t ht _ _ (add_left_cancel he)
  have wcomm (N : M) (h : Commute J N) : Commute W N := by
    show W*N=N*W
    apply cancel_scalar q hq
    calc
      q • (W*N) = W*(N*J)*W := by
        rw [mul_assoc W (N*J) W,mul_assoc N J W,hJW,
          Matrix.mul_smul,mul_one,Matrix.mul_smul]
      _ = W*(J*N)*W := by rw [h.eq]
      _ = q • (N*W) := by
        rw [← mul_assoc W J N,hWJ,Matrix.smul_mul,one_mul,Matrix.smul_mul]
  exact ⟨jcomm N hc,wcomm N (jcomm N hc)⟩

/-- Algebraic change of normalization. No geometric statement is
used in this lemma. Only the two actual inverse identities and the
nonzero scalars are consumed. -/
theorem normalization (W H J N0 N1 : M) (q t : Extension)
    (hq : q≠0) (ht : t≠0)
    (hH : H=W+t • (1 : M))
    (hWJ : W*J=q • (1 : M)) (hJW : J*W=q • (1 : M))
    (h0 : CommutatorIdentities.cross H J N0=0)
    (h1 : CommutatorIdentities.cross H J N1=0)
    (ho : CommutatorIdentities.odd N0 N1 J=0) :
    Commute W N0 ∧ Commute W N1 ∧ Commute N0 N1 := by
  obtain ⟨hJ0,hW0⟩ := cross_normalization W H J N0 q t hq ht hH hWJ hJW h0
  obtain ⟨hJ1,hW1⟩ := cross_normalization W H J N1 q t hq ht hH hWJ hJW h1
  refine ⟨hW0,hW1,?_⟩
  show N0*N1=N1*N0
  apply cancel_scalar q hq
  have he : N0*J*N1=N1*J*N0 := sub_eq_zero.mp ho
  calc
    q • (N0*N1) = (N0*J*N1)*W := by
      rw [mul_assoc N0 J N1,hJ1.eq,← mul_assoc N0 N1 J,
        mul_assoc (N0*N1) J W,hJW,Matrix.mul_smul,mul_one]
    _ = (N1*J*N0)*W := by rw [he]
    _ = q • (N1*N0) := by
      rw [mul_assoc N1 J N0,hJ0.eq,← mul_assoc N1 N0 J,
        mul_assoc (N1*N0) J W,hJW,Matrix.mul_smul,mul_one]

/-- The two normalized physical pencils and their original common inverse. -/
theorem normalized_pencil_identities :
    Hm*Fref=Hl*Fref+(emm-ell) • (1 : M) ∧
    (Hl*Fref)*(Iref*Jl)=ql • (1 : M) ∧
    (Iref*Jl)*(Hl*Fref)=ql • (1 : M) := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
  have hFI : Fref*Iref=1 := inv_left _ Iref_nonzero
  have hIF : Iref*Fref=1 := inv_right _ Iref_nonzero
  have hH : H=W+(emm-ell) • (1 : M) := by
    dsimp [H,W]
    rw [← even_binding.1,← even_binding.2,Matrix.add_mul,Matrix.add_mul,
      Matrix.smul_mul,Matrix.smul_mul,hIF]
    module
  have hWJ : W*J=ql • (1 : M) := by
    dsimp [W,J]
    calc
      _ = Hl*(Fref*Iref)*Jl := by noncomm_ring
      _ = _ := by rw [hFI,mul_one,inverse_left.1]
  have hJW : J*W=ql • (1 : M) := by
    dsimp [J,W]
    calc
      _ = Iref*(Jl*Hl)*Fref := by noncomm_ring
      _ = _ := by rw [inverse_left.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  exact ⟨hH,hWJ,hJW⟩

theorem normalized_triple_binding (X Y : M) :
    (X*Fref)*(Iref*Jl)*(Y*Fref)=(X*Jl*Y)*Fref := by
  calc
    _ = (X*(Fref*Iref)*Jl*Y)*Fref := by noncomm_ring
    _ = _ := by rw [show Fref*Iref=1 from inv_left _ Iref_nonzero,mul_one]

/-- Recover the original receiving commutation from a normalized cross
equation, for either original odd slice and without an odd-commutator premise. -/
theorem original_cross_of_normalized (h : Fin 2)
    (hc : Commute (Hl*Fref) (N h*Fref)) :
    Commute (V 0*Fref) (V (ActualNumerators.oddIndex h)*Fref) := by
  have hW : Hl*Fref=V 0*Fref+ell • (1 : M) := by
    rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,
      show V 1*Fref=1 from inv_right _ Iref_nonzero]
  have hB : N h*Fref=qoActual • (V (ActualNumerators.oddIndex h)*Fref) := by
    rw [odd_binding_actual,Matrix.smul_mul]
  have he := hc.eq
  rw [hW,hB] at he
  simp only [Matrix.mul_smul,Matrix.smul_mul] at he
  have he := cancel_scalar _ qo_nonzero _ _ he
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at he
  exact add_right_cancel he

theorem original_cross_of_reduced (h : Fin 2)
    (hc : CommutatorIdentities.cross Hm Jl (N h)=0) :
    Commute (V 0*Fref) (V (ActualNumerators.oddIndex h)*Fref) := by
  obtain ⟨hH,hWJ,hJW⟩ := normalized_pencil_identities
  have hx : CommutatorIdentities.cross (Hm*Fref) (Iref*Jl) (N h*Fref)=0 := by
    have he : Hm*Jl*N h=N h*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N h*Fref)-
      (N h*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [normalized_triple_binding,he,sub_self]
  exact original_cross_of_normalized h
    (cross_normalization (Hl*Fref) (Hm*Fref) (Iref*Jl) (N h*Fref)
      ql (emm-ell) ql_nonzero (sub_ne_zero.mpr roots_distinct.symm)
      hH hWJ hJW hx).2

/-- Transport the two reduced coefficient families back to the
original four matrices and the original receiving reference. -/
theorem original_commutes (hc : CrossZeros) (ho : OddZeros) :
    Commute (V 0*Fref) (V 2*Fref) ∧
    Commute (V 2*Fref) (V 3*Fref) := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
  let B := N 0*Fref
  let C := N 1*Fref
  obtain ⟨hH,hWJ,hJW⟩ := normalized_pencil_identities
  have hx (i : Fin 2) :
      CommutatorIdentities.cross H J (N i*Fref)=0 := by
    have he : Hm*Jl*N i=N i*Jl*Hm := sub_eq_zero.mp (cross_left hc i)
    change (Hm*Fref)*(Iref*Jl)*(N i*Fref)-
      (N i*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [normalized_triple_binding,he,sub_self]
  have hy : CommutatorIdentities.odd B C J=0 := by
    have he : N 0*Jl*N 1=N 1*Jl*N 0 := sub_eq_zero.mp (odd_left ho)
    change (N 0*Fref)*(Iref*Jl)*(N 1*Fref)-
      (N 1*Fref)*(Iref*Jl)*(N 0*Fref)=0
    simp only [normalized_triple_binding,he,sub_self]
  obtain ⟨hb,_,hbc⟩ := normalization W H J B C ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW (hx 0) (hx 1) hy
  have hB : B=qoActual • (V 2*Fref) := by
    simpa [B,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 0)
  have hC : C=qoActual • (V 3*Fref) := by
    simpa [C,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 1)
  constructor
  · exact original_cross_of_normalized 0 hb
  · have he := hbc.eq
    rw [hB,hC] at he
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
    exact cancel_scalar _ (mul_ne_zero qo_nonzero qo_nonzero) _ _ he

theorem descend_commute (i j : Fin 4)
    (h : Commute (V i*Fref) (V j*Fref)) :
    Commute (value i*inv iRef) (value j*inv iRef) := by
  have he := h.eq
  change (V i*Fref)*(V j*Fref)=(V j*Fref)*(V i*Fref) at he
  have hf : Fref=(inv iRef).map inclusion := by
    unfold Fref Iref V
    rw [← inv_map]
    rfl
  rw [hf] at he
  simp only [V,← Matrix.map_mul] at he
  show (value i*inv iRef)*(value j*inv iRef)=
    (value j*inv iRef)*(value i*inv iRef)
  ext a b
  apply inclusion_injective
  exact congrFun (congrFun he a) b

end
end Brent.Paper2.Nonlinear.MarkedDescentFinal
