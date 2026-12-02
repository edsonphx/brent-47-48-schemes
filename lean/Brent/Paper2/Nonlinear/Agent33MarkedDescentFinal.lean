import Brent.Paper2.Nonlinear.Agent33MarkedDescentChart

/-! Final normalization. The chart unit is certified through a
symmetric polynomial in the ORIGINAL normalized receiving matrix.
It is not asserted merely because the generic reference is a unit. -/
namespace Brent.Paper2.Nonlinear.Agent33MarkedDescentFinal
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentPencils
open Agent33MarkedDescentChart
open Residual Receiving
open RelativeReceivingRoot (actualSource actualInput)
open RelativeSourceSubstitution (ctx)
open RelativeGraphSource (movingBase ne_of_regular)
open ActualReceiverRemainder (value iRef iRef_nonzero)
open PhysicalReference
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchorRef_nonzero : (receiving anchorSource anchorInput 1).det≠0 := by
  decide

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
  decide

theorem norm_nonzero : normMatrix.det≠0 :=
  (Matrix.isUnit_iff_isUnit_det.mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx norm_regular norm_anchor_nonzero)).ne_zero

def A : M := Z.map inclusion
def Iref : M := V 1
def Fref : M := inv Iref

theorem Iref_nonzero : Iref.det≠0 := by
  have h := fun hz => iRef_nonzero (inclusion_injective (by simpa using hz))
  change ((iRef).map inclusion).det≠0
  rw [← determinant_map]
  exact h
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
  exact left_ne_zero_of_mul h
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
    simp only [B,refA,cache_eq,← R,← RI,← U,mul_assoc,hIR,mul_one]
  intro hz
  have hzero : Hl*Jl=0 := by rw [inverse_left.1,hz,zero_smul]
  have hJzero : Jl=0 := by
    have he := congrArg (fun T : M => inv Hl*T) hzero
    simpa only [← mul_assoc,inv_left _ Hl_nonzero,one_mul,mul_zero] using he
  have he : (1 : M)+c • (s • (1 : M)-B)=0 := by
    have he := congrArg (fun T : M => R*T) hJzero
    rw [hJ,Matrix.mul_add,Matrix.mul_smul,← mul_assoc R RI,hRI,one_mul,mul_zero] at he
    exact he
  have hs : (∑ i : Fin 4, B (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))=2*s := by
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
  have hh : Hl=0 := by
    -- Expand the factored form using the exact reference identity.
    calc
      Hl = ((1 : M)+c • B)*R := by rw [hH,Matrix.add_mul,one_mul,Matrix.smul_mul,hBR]
      _ = 0 := by rw [hzH,zero_mul]
  exact Hl_nonzero (by rw [hh,Matrix.det_zero])

theorem cancel_scalar (q : Extension) (hq : q≠0) (B C : M)
    (h : q • B=q • C) : B=C := by
  ext i j
  apply mul_left_cancel₀ hq
  exact congrFun (congrFun h i) j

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
  have jcomm (N : M) (h : CommutatorIdentities.cross H J N=0) : Commute J N := by
    have he := sub_eq_zero.mp h
    rw [hH,Matrix.add_mul,Matrix.smul_mul,one_mul,hWJ,
      Matrix.mul_add,Matrix.mul_smul,mul_one,hJW] at he
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one,← mul_assoc] at he
    have he' : t • (J*N)=t • (N*J) := by
      apply add_left_cancel (a:=q • N)
      exact he
    exact cancel_scalar t ht _ _ he'
  have hJ0 := jcomm N0 h0
  have hJ1 := jcomm N1 h1
  have wcomm (N : M) (h : Commute J N) : Commute W N := by
    apply cancel_scalar q hq
    calc
      _ = W*(N*J)*W := by
        rw [← h.eq,← mul_assoc,hWJ,Matrix.smul_mul,one_mul]
      _ = _ := by
        rw [mul_assoc N J W,hJW,Matrix.mul_smul,mul_one,Matrix.mul_smul]
  refine ⟨wcomm N0 hJ0,wcomm N1 hJ1,?_⟩
  apply cancel_scalar q hq
  have he := sub_eq_zero.mp ho
  have hh := congrArg (fun X : M => X*W) he
  rw [← hJ1.eq,← hJ0.eq] at hh
  simpa only [mul_assoc,hJW,Matrix.mul_smul,mul_one] using hh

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
  have hx (i : Fin 2) :
      CommutatorIdentities.cross H J (N i*Fref)=0 := by
    unfold CommutatorIdentities.cross
    have he := sub_eq_zero.mp (cross_left hc i)
    apply sub_eq_zero.mpr
    dsimp [H,J]
    calc
      _ = (Hm*(Fref*Iref)*Jl*N i)*Fref := by noncomm_ring
      _ = (N i*Jl*Hm)*Fref := by rw [hFI,mul_one,he]
      _ = _ := by calc
        _ = (N i*(Fref*Iref)*Jl*Hm)*Fref := by rw [hFI,mul_one]
        _ = _ := by noncomm_ring
  have hy : CommutatorIdentities.odd B C J=0 := by
    unfold CommutatorIdentities.odd
    have he := sub_eq_zero.mp (odd_left ho)
    apply sub_eq_zero.mpr
    dsimp [B,C,J]
    calc
      _ = (N 0*(Fref*Iref)*Jl*N 1)*Fref := by noncomm_ring
      _ = (N 1*Jl*N 0)*Fref := by rw [hFI,mul_one,he]
      _ = _ := by rw [← hFI,mul_assoc]; noncomm_ring
  obtain ⟨hb,_,hbc⟩ := normalization W H J B C ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW (hx 0) (hx 1) hy
  have hW : W=V 0*Fref+ell • (1 : M) := by
    dsimp [W]
    rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,hIF]
  have hB : B=qoActual • (V 2*Fref) := by
    dsimp [B]
    rw [odd_binding_actual,Matrix.smul_mul]
    rfl
  have hC : C=qoActual • (V 3*Fref) := by
    dsimp [C]
    rw [odd_binding_actual,Matrix.smul_mul]
    rfl
  constructor
  · have he := hb.eq
    rw [hW,hB,Matrix.mul_smul,Matrix.smul_mul] at he
    have he := cancel_scalar _ qo_nonzero _ _ he
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.one_mul,Matrix.mul_one] at he
    exact add_right_cancel he
  · have he := hbc.eq
    rw [hB,hC,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul] at he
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

theorem marked_receiving (hc : CrossZeros) (ho : OddZeros) :
    ActualPhysicalClosure.ReceivingCompatible :=
  ActualReceiverFinalComposition.receiving_of_two_commutes
    (descend_commute 0 2 (original_commutes hc ho).1)
    (descend_commute 2 3 (original_commutes hc ho).2)

theorem marked_lower (hc : CrossZeros) (ho : OddZeros) :
    (151 : WithBot ℕ∞)≤ringKrullDim DPS48LocalRing :=
  (Geometry.MovingCoreSlice.catalogue_lower (marked_receiving hc ho)).trans
    Geometry.CatalogueFormalComparison.dimension_le

theorem marked_dimension_rank (hc : CrossZeros) (ho : OddZeros) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    (descend_commute 0 2 (original_commutes hc ho).1)
    (descend_commute 2 3 (original_commutes hc ho).2)

end
end Brent.Paper2.Nonlinear.Agent33MarkedDescentFinal
