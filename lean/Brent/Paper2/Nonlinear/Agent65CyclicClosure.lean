import Brent.Paper2.Nonlinear.Agent48WeightedCyclicity
import Brent.Paper2.Nonlinear.Agent46FinalTheoremOneCross

/-! Agent 29: a single marked weighted odd equation suffices, once
the first cross family is established. The weighted cyclic generator
is the actual matrix of Agent 48, not an additional hypothesis. -/
namespace Brent.Paper2.Nonlinear.Agent65CyclicClosure
open scoped BigOperators
open Residual Receiving
open RelativeSpectralCoordinates (krylov eq_of_cyclic_row)
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentChart Agent33MarkedDescentFinal
open Receiving.ActualCrossQuotient
open Agent46FinalTheorem (OneAxes one_cross single_cross)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _

section General
variable {K : Type*} [Field K] [DecidableEq K]
local notation "Mat" => Matrix (Fin 8) (Fin 8) K

/-- A cyclic row determines all centralizer elements as polynomials
of degree less than eight in the generator, without grading. -/
theorem cyclic_polynomial (G T : Mat) (hu : IsUnit (krylov G))
    (ht : Commute G T) :
    ∃ c : Fin 8 → K, T=∑ i : Fin 8,c i • G^i.val := by
  let L := krylov G
  have hd : L.det≠0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  let c : Fin 8 → K := fun i => (T*inv L) 0 i
  let S : Mat := ∑ i : Fin 8,c i • G^i.val
  have hs : Commute G S := by
    show G*S=S*G
    simp only [S,Finset.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [((Commute.refl G).pow_right i.val).eq]
  have hmul : (T*inv L)*L=T := by
    rw [mul_assoc,inv_left _ hd,mul_one]
  have hrow (j : Fin 8) : T 0 j=S 0 j := by
    calc
      T 0 j = ((T*inv L)*L) 0 j := by rw [hmul]
      _ = S 0 j := by
        simp only [Matrix.mul_apply, S, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul,c,L,krylov]
  refine ⟨c,?_⟩
  exact eq_of_cyclic_row G 1 1 T S (by simp) (by simp) hu
    (by simpa using ht) (by simpa using hs) hrow

theorem cyclic_centralizer_commutes (G T U : Mat)
    (hu : IsUnit (krylov G)) (ht : Commute G T) (hv : Commute G U) :
    Commute T U := by
  obtain ⟨c,hc⟩ := cyclic_polynomial G T hu ht
  show T*U=U*T
  rw [hc,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul,Matrix.mul_smul,(hv.pow_left i.val).eq]

theorem inverse_commutes (W B : Mat) (hd : W.det≠0)
    (h : Commute W B) : Commute (inv W) B := by
  show inv W*B=B*inv W
  calc
    inv W*B = (inv W*B)*(W*inv W) := by rw [inv_right _ hd,mul_one]
    _ = inv W*(B*W)*inv W := by noncomm_ring
    _ = inv W*(W*B)*inv W := by rw [h.eq]
    _ = B*inv W := by rw [← mul_assoc (inv W) W B,inv_left _ hd,one_mul]

/-- The actual weighted odd equation is a commutator with the
weighted generator as soon as the first cross equation holds. -/
theorem one_pencil (W B C : Mat) (hd : W.det≠0)
    (hb : Commute W B)
    (ho : B*inv W*C=C*inv W*B)
    (hcyc : IsUnit (krylov (B*inv W))) : Commute B C := by
  have hi := inverse_commutes W B hd hb
  have hG : Commute (B*inv W) C := by
    show B*inv W*C=C*(B*inv W)
    calc
      B*inv W*C = C*inv W*B := ho
      _ = C*(B*inv W) := by rw [mul_assoc,hi.eq]
  have hB : Commute (B*inv W) B := by
    show (B*inv W)*B=B*(B*inv W)
    rw [mul_assoc,hi.eq]
  exact cyclic_centralizer_commutes _ _ _ hcyc hB hG
end General

/-- Actual marked generator is the normalized first odd receiving slice. -/
theorem gen_binding :
    ActualReceiverCyclic.gen.map inclusion=V 2*Fref := by
  unfold ActualReceiverCyclic.gen V Fref Iref
  rw [← inv_map,← Matrix.map_mul]

theorem weighted_actual :
    Agent48WeightedCyclicity.weighted=
      (V 2*Fref)*inv (A+ell • (1 : M)) := by
  rw [Agent48WeightedCyclicity.weighted_binding,gen_binding]

/-- The marked compatibility implication consumes just one cross
evaluation and one odd evaluation in the same ordered chart. -/
theorem original_commutes_one_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    Commute (V 0*Fref) (V 2*Fref) ∧
    Commute (V 2*Fref) (V 3*Fref) := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
  let B := V 2*Fref
  let C := V 3*Fref
  have hFI : Fref*Iref=1 := inv_left _ Iref_nonzero
  have hIF : Iref*Fref=1 := inv_right _ Iref_nonzero
  have hW : W=A+ell • (1 : M) := by
    dsimp [W]
    rw [A_binding,← even_binding.1,Matrix.add_mul,Matrix.smul_mul,hIF]
  have hd : W.det≠0 := by rw [hW]; exact Aell_nonzero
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
  have hTriple (X Y : M) :
      (X*Fref)*(Iref*Jl)*(Y*Fref)=(X*Jl*Y)*Fref := by
    calc
      _ = (X*(Fref*Iref)*Jl*Y)*Fref := by noncomm_ring
      _ = _ := by rw [hFI,mul_one]
  have hb0 : N 0*Fref=qoActual • B := by
    simpa [B,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 0)
  have hb1 : N 1*Fref=qoActual • C := by
    simpa [C,ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 1)
  have hx : CommutatorIdentities.cross H J (N 0*Fref)=0 := by
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [hTriple,he,sub_self]
  have hbScaled := single_cross W H J (N 0*Fref) ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW hx
  have hb : Commute W B := by
    have he := hbScaled.eq
    rw [hb0,Matrix.mul_smul,Matrix.smul_mul] at he
    exact cancel_scalar _ qo_nonzero _ _ he
  have hOddScaled : (N 0*Fref)*J*(N 1*Fref)=(N 1*Fref)*J*(N 0*Fref) := by
    change (N 0*Fref)*(Iref*Jl)*(N 1*Fref)=(N 1*Fref)*(Iref*Jl)*(N 0*Fref)
    rw [hTriple,hTriple,sub_eq_zero.mp ho]
  have hOdd : B*J*C=C*J*B := by
    rw [hb0,hb1] at hOddScaled
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hOddScaled
    exact cancel_scalar _ (mul_ne_zero qo_nonzero qo_nonzero) _ _ hOddScaled
  have hJ : J=ql • inv W := by
    calc
      J = inv W*(W*J) := by rw [← mul_assoc,inv_left _ hd,one_mul]
      _ = ql • inv W := by rw [hWJ,Matrix.mul_smul,mul_one]
  have hWeighted : B*inv W*C=C*inv W*B := by
    rw [hJ] at hOdd
    simp only [Matrix.mul_smul,Matrix.smul_mul] at hOdd
    exact cancel_scalar _ ql_nonzero _ _ hOdd
  have hcyc : IsUnit (krylov (B*inv W)) := by
    rw [hW]
    change IsUnit (krylov ((V 2*Fref)*inv (A+ell • (1 : M))))
    rw [← weighted_actual]
    exact Agent48WeightedCyclicity.weighted_krylov
  refine ⟨?_,one_pencil W B C hd hb hWeighted hcyc⟩
  have he := hb.eq
  rw [hW,A_binding] at he
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at he
  exact add_right_cancel he

theorem marked_receiving_of_one_cross_one_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    ActualPhysicalClosure.ReceivingCompatible := by
  obtain ⟨h02,h23⟩ := original_commutes_one_odd hc ho
  exact ActualReceiverFinalComposition.receiving_of_two_commutes
    (descend_commute 0 2 h02) (descend_commute 2 3 h23)

theorem dimension_rank_of_one_cross_one_odd
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dps48_dimension_and_rank (marked_receiving_of_one_cross_one_odd hc ho)

theorem dimension_rank_of_one_axes_one_odd (ha : OneAxes)
    (ho : CommutatorIdentities.odd (N 0) (N 1) Jl=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  dimension_rank_of_one_cross_one_odd (one_cross ha) ho

end
end Brent.Paper2.Nonlinear.Agent65CyclicClosure
