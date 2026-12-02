import Brent.Paper2.Nonlinear.Agent48WeightedCyclicity
import Brent.Paper2.Nonlinear.Agent46FinalTheoremOneCross

/-! Agent 12: replace both-chart odd vanishing by one physical
odd evaluation, using the actual weighted cyclicity certificate.
The final dependency is one cross family and the left odd chart. -/
namespace Brent.Paper2.Nonlinear.Agent48SingleOdd
open Agent33MarkedDescentRoots Agent33MarkedDescentField Agent33MarkedDescentNaturality
open Agent33MarkedDescentChart Agent33MarkedDescentFinal
open Agent46FinalTheorem
open Agent48WeightedCyclicity (weighted weighted_krylov weighted_binding)
open Residual Receiving
open RelativeSpectralCoordinates (krylov eq_of_cyclic_row)
open ActualReceiverCyclic (gen)
open ActualReceiverRemainder (value iRef)
open Receiving.ActualCrossQuotient
open Agent27RankSource (base firstRoot secondRoot)
open scoped BigOperators
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq GenericField := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- A cyclic row implies a commutative centralizer. Construct the
polynomial coefficients from the inverse Krylov matrix; this is
not an assumption about a spectrum or diagonalizability. -/
theorem centralizer_commutes (T B C : M) (ht : IsUnit (krylov T))
    (hb : Commute T B) (hc : Commute T C) : Commute B C := by
  let K := krylov T
  have hk : K.det≠0 := (Matrix.isUnit_iff_isUnit_det.mp ht).ne_zero
  let a : Fin 8 → Extension := fun i => (B*inv K) 0 i
  let X : M := ∑ i : Fin 8,a i • T^i.val
  have hx : Commute T X := by
    show T*X=X*T
    simp only [X,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [((Commute.refl T).pow_right i.val).eq]
  have hr : ∀ j : Fin 8,B 0 j=X 0 j := by
    intro j
    have h := congrArg (fun Y : M => Y 0 j)
      (show (B*inv K)*K=B by rw [mul_assoc,inv_left _ hk,mul_one])
    simpa only [X,a,K,krylov,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul] using h.symm
  have he : B=X :=
    eq_of_cyclic_row T (1 : M) (1 : M) B X (by simp) (by simp) ht
      (by simpa using hb) (by simpa using hx) hr
  rw [he]
  show X*C=C*X
  simp only [X,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,Matrix.mul_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hc.pow_left i.val).eq]

/-- Single left-chart odd relation and a single cross relation
give both original commutators, without invertibility of either
odd slice and without the right-chart odd relation. -/
theorem original_commutes_single_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    Commute (V 0*Fref) (V 2*Fref) ∧
      Commute (V 2*Fref) (V 3*Fref) := by
  let W : M := A+ell • (1 : M)
  let H : M := A+emm • (1 : M)
  let J := Iref*Jl
  let B := V 2*Fref
  let C := V 3*Fref
  have hFI : Fref*Iref=1 := inv_left _ Iref_nonzero
  have hIF : Iref*Fref=1 := inv_right _ Iref_nonzero
  have hW : Hl*Fref=W := by
    rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,hIF]
    exact congrArg (fun X : M => X+ell • (1 : M)) A_binding.symm
  have hH : Hm*Fref=H := by
    rw [← even_binding.2,Matrix.add_mul,Matrix.smul_mul,hIF]
    exact congrArg (fun X : M => X+emm • (1 : M)) A_binding.symm
  have hshift : H=W+(emm-ell) • (1 : M) := by
    dsimp [H,W]
    module
  have hWJ : W*J=ql • (1 : M) := by
    rw [← hW]
    dsimp [J]
    calc
      _ = Hl*(Fref*Iref)*Jl := by noncomm_ring
      _ = _ := by rw [hFI,mul_one,inverse_left.1]
  have hJW : J*W=ql • (1 : M) := by
    rw [← hW]
    dsimp [J]
    calc
      _ = Iref*(Jl*Hl)*Fref := by noncomm_ring
      _ = _ := by rw [inverse_left.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  have hB : N 0*Fref=qoActual • B := by
    simpa [B,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 0)
  have hC : N 1*Fref=qoActual • C := by
    simpa [C,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 1)
  have hTriple (X Y : M) :
      (X*Fref)*J*(Y*Fref)=(X*Jl*Y)*Fref := by
    dsimp [J]
    calc
      _ = (X*(Fref*Iref)*Jl*Y)*Fref := by noncomm_ring
      _ = _ := by rw [hFI,mul_one]
  have hx : CommutatorIdentities.cross H J (qoActual • B)=0 := by
    rw [← hH,← hB]
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*J*(N 0*Fref)-(N 0*Fref)*J*(Hm*Fref)=0
    simp only [hTriple,he,sub_self]
  have hscaled := single_cross W H J (qoActual • B) ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hshift hWJ hJW hx
  have hb : Commute W B := by
    show W*B=B*W
    apply cancel_scalar qoActual qo_nonzero
    simpa only [Matrix.mul_smul,Matrix.smul_mul] using hscaled.eq
  have hdet : W.det≠0 := Aell_nonzero
  have hJ : J=ql • inv W := by
    calc
      J = inv W*(W*J) := by rw [← mul_assoc,inv_left _ hdet,one_mul]
      _ = _ := by rw [hWJ,Matrix.mul_smul,mul_one]
  have hi : Commute (inv W) B := by
    show inv W*B=B*inv W
    calc
      _ = inv W*(B*W)*inv W := by
        rw [mul_assoc (inv W) (B*W) (inv W),mul_assoc B W (inv W),
          inv_right _ hdet,mul_one]
      _ = inv W*(W*B)*inv W := by rw [hb.eq]
      _ = _ := by rw [← mul_assoc (inv W) W B,inv_left _ hdet,one_mul]
  have hgen : gen.map inclusion=B := by
    unfold gen B V Fref Iref
    rw [Matrix.map_mul,inv_map] <;> rfl
  have hweight : weighted=B*inv W := by
    rw [weighted_binding,hgen]
  have hTB : Commute weighted B := by
    rw [hweight]
    show (B*inv W)*B=B*(B*inv W)
    rw [mul_assoc,hi.eq]
  have hy : (N 0*Fref)*J*(N 1*Fref)=(N 1*Fref)*J*(N 0*Fref) := by
    have he : N 0*Jl*N 1=N 1*Jl*N 0 := sub_eq_zero.mp ho
    rw [hTriple,hTriple,he]
  rw [hB,hC,hJ] at hy
  have hy' : (qoActual*ql*qoActual) • (B*inv W*C)=
      (qoActual*ql*qoActual) • (C*inv W*B) := by
    simpa only [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_assoc] using hy
  have hy'' := cancel_scalar _ (mul_ne_zero (mul_ne_zero qo_nonzero ql_nonzero)
    qo_nonzero) _ _ hy'
  have hTC : Commute weighted C := by
    rw [hweight]
    show (B*inv W)*C=C*(B*inv W)
    rw [hy'',mul_assoc,hi.eq]
  have hBC := centralizer_commutes weighted B C weighted_krylov hTB hTC
  have hAB : Commute A B := by
    have he := hb.eq
    simp only [W,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one] at he
    exact add_right_cancel he
  exact ⟨A_binding ▸ hAB,hBC⟩

/-- Only 224 left-chart coefficients are requested. The other 224
entries of the full packed vector are not assumptions of this result. -/
def LeftOddRows : Prop :=
  ∀ (g : Fin 2) (k : Fin 7) (i j : Fin 4),
    Agent29FinalRemainder.packed base gv firstRoot secondRoot
      (Agent28OddJetCoefficients.column g 0 k i j)=0

theorem left_coefficients (h : LeftOddRows) (k : Fin 7) :
    Agent29FinalRemainder.coefficient base gv firstRoot secondRoot 0 k=0 := by
  ext i j
  by_cases he : i.val/4=j.val/4
  · let g : Fin 2 := Fin.ofNat 2 (i.val/4)
    let a : Fin 4 := Fin.ofNat 4 i.val
    let d : Fin 4 := Fin.ofNat 4 j.val
    have hi := i.isLt
    have hj := j.isLt
    have hia : Agent28OddJetCoefficients.physIndex g a=i := by
      apply Fin.ext
      change 4*((i.val/4)%2)+i.val%4=i.val
      omega
    have hjd : Agent28OddJetCoefficients.physIndex g d=j := by
      apply Fin.ext
      change 4*((i.val/4)%2)+j.val%4=j.val
      omega
    have hz := h g k a d
    rw [Agent29FinalRemainder.packed_column,hia,hjd] at hz
    exact hz
  · exact Agent29FinalRemainder.coefficient_even generic_open 0 k i j he

theorem odd_left_of_rows (h : LeftOddRows) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 := by
  have he := Agent29FinalRemainder.physical_lift genericMap generic_open
    Agent34PhysicalUnits.actual_ccd_nonzero (Agent34PhysicalUnits.receiver_reference 0)
    (Agent34PhysicalUnits.omega_nonzero 0) 0 chartLeft chartRight chart_cubic
  change CommutatorIdentities.odd (N 0) (N 1) Jl=_ at he
  rw [he]
  simp [Agent29FinalRemainder.liftSeven,left_coefficients h]

theorem marked_receiving_of_single_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    ActualPhysicalClosure.ReceivingCompatible := by
  obtain ⟨h02,h23⟩ := original_commutes_single_odd hc ho
  exact ActualReceiverFinalComposition.receiving_of_two_commutes
    (descend_commute 0 2 h02) (descend_commute 2 3 h23)

theorem dimension_rank_of_one_axes_left_odd (ha : OneAxes) (ho : LeftOddRows) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (marked_receiving_of_single_odd
    (one_cross ha) (odd_left_of_rows ho))

end
end Brent.Paper2.Nonlinear.Agent48SingleOdd
