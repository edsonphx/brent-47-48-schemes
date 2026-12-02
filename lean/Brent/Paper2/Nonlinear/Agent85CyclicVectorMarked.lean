import Brent.Paper2.Nonlinear.Agent85CyclicVector

/-! Agent 49. Integrate the direct polynomial row certificate
with the actual marked single-axis route. In particular the
weighted odd commutator is recovered from the unweighted
physical slice using actual cyclicity, not a new assumption
of commutation with the weighted generator. -/
namespace Brent.Paper2.Nonlinear.Agent85CyclicVector
open scoped BigOperators
open Residual Receiving
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentChart
open Agent33MarkedDescentFinal
open Receiving.ActualCrossQuotient
open ActualReceiverRemainder (value iRef)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- Extract the original first cross commutator separately from
the odd hypothesis. This is the first half of the actual
single-pencil transport. -/
theorem first_cross_of_single_axis (ha : Agent66Completion.SingleAxis) :
    Commute (value 0*inv iRef) (value 2*inv iRef) := by
  have hc := Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha)
  let W : M := Hl*Fref
  let H : M := Hm*Fref
  let J : M := Iref*Jl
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
      _=Hl*(Fref*Iref)*Jl := by noncomm_ring
      _=_ := by rw [hFI,mul_one,inverse_left.1]
  have hJW : J*W=ql • (1 : M) := by
    dsimp [J,W]
    calc
      _=Iref*(Jl*Hl)*Fref := by noncomm_ring
      _=_ := by rw [inverse_left.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  have hx : CommutatorIdentities.cross H J (N 0*Fref)=0 := by
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    rw [Agent72MarkedOdd.triple_binding,Agent72MarkedOdd.triple_binding,he,sub_self]
  have hb := Agent46FinalTheorem.single_cross W H J (N 0*Fref) ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW hx
  have hW : W=V 0*Fref+ell • (1 : M) := by
    dsimp [W]
    rw [← even_binding.1,Matrix.add_mul,Matrix.smul_mul,hIF]
  have hB : N 0*Fref=qoActual • (V 2*Fref) := by
    simpa [ActualNumerators.oddIndex,Matrix.smul_mul] using
      congrArg (fun X : M => X*Fref) (odd_binding_actual 0)
  have he := hb.eq
  rw [hW,hB] at he
  simp only [Matrix.mul_smul,Matrix.smul_mul] at he
  have he := cancel_scalar _ qo_nonzero _ _ he
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at he
  exact descend_commute 0 2 (add_right_cancel he)

/-- The original normalized generator commutes with the actual
quadratic pencil norm and its adjugate after SingleAxis. -/
theorem norm_commutes (ha : Agent66Completion.SingleAxis) :
    Commute Agent72MarkedOdd.B normMatrix := by
  have hz : Commute Z Agent72MarkedOdd.B := first_cross_of_single_axis ha
  have hz2 : Z*Z*Agent72MarkedOdd.B=Agent72MarkedOdd.B*(Z*Z) := by
    simpa only [pow_two] using (hz.pow_left 2).eq
  show Agent72MarkedOdd.B*normMatrix=normMatrix*Agent72MarkedOdd.B
  simp only [normMatrix,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
  rw [hz2,hz.eq]

theorem adjNorm_commutes (ha : Agent66Completion.SingleAxis) :
    Commute Agent72MarkedOdd.B Agent72MarkedOdd.adjNorm := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix Agent72MarkedOdd.B
    norm_nonzero (norm_commutes ha).symm
  show Agent72MarkedOdd.B*Agent72MarkedOdd.adjNorm=
    Agent72MarkedOdd.adjNorm*Agent72MarkedOdd.B
  rw [Agent72MarkedOdd.adjNorm,ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero,
    Matrix.mul_smul,Matrix.smul_mul,hi.symm.eq]

/-- The polynomial certificate supplies both coefficient matrices
of the denominator-cleared weighted odd numerator. The original
cyclicity is essential here: it establishes that the adjugate and
the second odd slice commute, rather than assuming it. -/
theorem marked_odd_of_certificate (ha : Agent66Completion.SingleAxis)
    (h : Certificate) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 := by
  have hB : IsUnit (RelativeSpectralCoordinates.krylov Agent72MarkedOdd.B) :=
    ActualReceiverCyclic.cyclic
  have hz : Commute Agent72MarkedOdd.B Z := (first_cross_of_single_axis ha).symm
  have hc : Commute Agent72MarkedOdd.B Agent72MarkedOdd.C := commute_of_certificate h
  have hj := adjNorm_commutes ha
  have hzc := Agent65CyclicClosure.cyclic_centralizer_commutes
    Agent72MarkedOdd.B Z Agent72MarkedOdd.C hB hz hc
  have hjc := Agent65CyclicClosure.cyclic_centralizer_commutes
    Agent72MarkedOdd.B Agent72MarkedOdd.adjNorm Agent72MarkedOdd.C hB hj hc
  have hd1 : Agent72MarkedOdd.defect1=0 := by
    unfold Agent72MarkedOdd.defect1
    apply sub_eq_zero.mpr
    calc
      _=Agent72MarkedOdd.adjNorm*(Agent72MarkedOdd.B*Agent72MarkedOdd.C) := by
        rw [hj.eq,mul_assoc]
      _=Agent72MarkedOdd.adjNorm*(Agent72MarkedOdd.C*Agent72MarkedOdd.B) := by
        rw [hc.eq]
      _=Agent72MarkedOdd.C*Agent72MarkedOdd.adjNorm*Agent72MarkedOdd.B := by
        rw [← mul_assoc,hjc.eq]
  have hd0 : Agent72MarkedOdd.defect0=0 := by
    unfold Agent72MarkedOdd.defect0
    apply sub_eq_zero.mpr
    calc
      _=Z*(Agent72MarkedOdd.B*Agent72MarkedOdd.adjNorm*Agent72MarkedOdd.C) := by
        rw [hz.eq]
        noncomm_ring
      _=Z*(Agent72MarkedOdd.C*Agent72MarkedOdd.adjNorm*Agent72MarkedOdd.B) := by
        rw [sub_eq_zero.mp hd1]
      _=Agent72MarkedOdd.C*Z*Agent72MarkedOdd.adjNorm*Agent72MarkedOdd.B := by
        calc
          _=(Z*Agent72MarkedOdd.C)*Agent72MarkedOdd.adjNorm*Agent72MarkedOdd.B := by
            noncomm_ring
          _=_ := by rw [hzc.eq]
  exact Agent72MarkedOdd.marked_odd_of_coefficients hd0 hd1

theorem dimension_rank_of_single_axis_certificate
    (ha : Agent66Completion.SingleAxis) (h : Certificate) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    (first_cross_of_single_axis ha) (commute_of_certificate h)

end
end Brent.Paper2.Nonlinear.Agent85CyclicVector
