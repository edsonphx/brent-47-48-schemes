import Brent.Paper2.Nonlinear.Agent72MarkedOddNumerator

/-! Agent 58: eliminate the constant marked numerator defect using the
actual norm-weighted cyclic generator, with no auxiliary root in the
remaining odd obligation. The first cross axis is still a premise.

Independent modular anchor replay at 3943, using the inverse of the
original slice change T6 = receiving2 + 3 * receiving3:
det(normMatrix0) = 3210,
det(krylov (-anchorGenerator * inv normMatrix0)) = 3920.
The source below uses the rational anchor, not modular vanishing. -/
namespace Brent.Paper2.Nonlinear.Agent94MarkedDefect0
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentChart
open Agent33MarkedDescentFinal Agent72MarkedOdd
open Residual Receiving Receiving.ActualCrossQuotient
open RelativeSourceSubstitution (ctx)
open RelativeSpectralCoordinates (krylov krylov_regular det_unit_of_regular)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- Unlike the ordered-pencil cyclicity check, this is entirely over
the original marked coefficient field. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem norm_weight_anchor_cyclic :
    (krylov Agent48WeightedCyclicity.Q0).det ≠ 0 := by
  decide

theorem norm_weight_cyclic :
    IsUnit (krylov Agent48WeightedCyclicity.Q) :=
  det_unit_of_regular ctx
    (krylov_regular ctx Agent48WeightedCyclicity.Q_regular)
    norm_weight_anchor_cyclic

/-- Extract only the first ordinary marked commutation from the single
cross equation. No odd equation is used here. -/
theorem ZB_of_cross
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0) :
    Commute Z B := by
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
    dsimp [W,J]
    calc
      _ = Iref*(Jl*Hl)*Fref := by noncomm_ring
      _ = _ := by rw [inverse_left.2,Matrix.mul_smul,mul_one,Matrix.smul_mul,hIF]
  have hx : CommutatorIdentities.cross H J (N 0*Fref)=0 := by
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    rw [triple_binding,triple_binding,sub_eq_zero.mp hc,sub_self]
  have hb := Agent46FinalTheorem.single_cross W H J (N 0*Fref)
    ql (emm-ell) ql_nonzero (sub_ne_zero.mpr roots_distinct.symm)
    hH hWJ hJW hx
  have hn : N 0*Fref=qoActual • (V 2*Fref) := by
    simpa [ActualNumerators.oddIndex] using odd_binding 0
  have he := hb.eq
  change (Hl*Fref)*(N 0*Fref)=(N 0*Fref)*(Hl*Fref) at he
  rw [hn,Matrix.mul_smul,Matrix.smul_mul] at he
  have hf := cancel_scalar _ qo_nonzero _ _ he
  rw [pencil_binding,A_binding] at hf
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at hf
  exact descend_commute 0 2 (add_right_cancel hf)

theorem ZB_of_single_axis (ha : Agent66Completion.SingleAxis) : Commute Z B :=
  ZB_of_cross (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha))

/-- The actual norm is a quadratic polynomial in the original Z. -/
theorem norm_commutes {T : FM} (h : Commute Z T) :
    Commute normMatrix T := by
  have hs : (Z*Z)*T=T*(Z*Z) := by
    calc
      _ = Z*(Z*T) := by noncomm_ring
      _ = Z*(T*Z) := by rw [h.eq]
      _ = (Z*T)*Z := by noncomm_ring
      _ = (T*Z)*Z := by rw [h.eq]
      _ = _ := by noncomm_ring
  show normMatrix*T=T*normMatrix
  simp only [normMatrix,Matrix.add_mul,Matrix.mul_add,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  rw [hs,h.eq]

theorem adjNorm_commutes {T : FM} (h : Commute Z T) :
    Commute adjNorm T := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix T norm_nonzero
    (norm_commutes h)
  show adjNorm*T=T*adjNorm
  rw [adjNorm,ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero,
    Matrix.smul_mul,Matrix.mul_smul,hi.eq]

/-- The linear coefficient vanishing identifies the ordinary
commutator with the norm-weighted cyclic generator, after cancellation
of the already certified nonzero norm determinant. -/
theorem BC_of_defect1 (hZB : Commute Z B) (h1 : defect1=0) :
    Commute B C := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix B norm_nonzero
    (norm_commutes hZB)
  have he : B*adjNorm*C=C*adjNorm*B := sub_eq_zero.mp h1
  rw [adjNorm,ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero] at he
  simp only [Matrix.mul_smul,Matrix.smul_mul] at he
  have hd : B*inv normMatrix*C=C*inv normMatrix*B := by
    ext i j
    apply mul_left_cancel₀ norm_nonzero
    exact congrFun (congrFun he i) j
  have hQB : Commute Agent48WeightedCyclicity.Q B := by
    change -(B*inv normMatrix)*B=B*(-(B*inv normMatrix))
    rw [neg_mul,mul_neg]
    congr 1
    calc
      B*inv normMatrix*B = B*(inv normMatrix*B) := by noncomm_ring
      _ = B*(B*inv normMatrix) := by rw [hi.eq]
  have hQC : Commute Agent48WeightedCyclicity.Q C := by
    change -(B*inv normMatrix)*C=C*(-(B*inv normMatrix))
    rw [neg_mul,mul_neg]
    congr 1
    calc
      B*inv normMatrix*C = C*inv normMatrix*B := hd
      _ = C*(B*inv normMatrix) := by rw [mul_assoc,hi.eq]
  exact Agent65CyclicClosure.cyclic_centralizer_commutes _ _ _
    norm_weight_cyclic hQB hQC

/-- Exact elimination of D0. This uses the actual unweighted generator
cyclicity as well as the new norm-weighted anchor certificate.
It does not assume D0, the marked numerator, or receiving compatibility. -/
theorem defect0_of_defect1 (hZB : Commute Z B) (h1 : defect1=0) :
    defect0=0 := by
  have hBC := BC_of_defect1 hZB h1
  have hcyc : IsUnit (krylov B) := ActualReceiverCyclic.cyclic
  have hZC : Commute Z C :=
    Agent65CyclicClosure.cyclic_centralizer_commutes _ _ _ hcyc hZB.symm hBC
  have hBN := adjNorm_commutes hZB
  have hCN := adjNorm_commutes hZC
  apply sub_eq_zero.mpr
  calc
    B*Z*adjNorm*C = (B*Z)*(C*adjNorm) := by rw [mul_assoc, hCN.eq]
    _ = B*(Z*C)*adjNorm := by noncomm_ring
    _ = B*(C*Z)*adjNorm := by rw [hZC.eq]
    _ = (B*C)*Z*adjNorm := by noncomm_ring
    _ = (C*B)*Z*adjNorm := by rw [hBC.eq]
    _ = C*(B*Z)*adjNorm := by noncomm_ring
    _ = C*(Z*B)*adjNorm := by rw [← hZB.eq]
    _ = (C*Z)*(B*adjNorm) := by noncomm_ring
    _ = (C*Z)*(adjNorm*B) := by rw [← hBN.eq]
    _ = C*Z*adjNorm*B := by noncomm_ring

theorem defect0_of_single_axis_defect1
    (ha : Agent66Completion.SingleAxis) (h1 : defect1=0) :
    defect0=0 := defect0_of_defect1 (ZB_of_single_axis ha) h1

theorem marked_odd_of_single_axis_defect1
    (ha : Agent66Completion.SingleAxis) (h1 : defect1=0) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 :=
  marked_odd_of_coefficients (defect0_of_single_axis_defect1 ha h1) h1

/-- The only remaining odd premise is the root-free linear coefficient
D1, rather than two coefficients or a matrix over the ordered-root
extension. -/
theorem dimension_rank_of_single_axis_defect1
    (ha : Agent66Completion.SingleAxis) (h1 : defect1=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 :=
  Agent66Completion.dimension_rank_of_single_axis_left_evaluation ha
    (marked_odd_of_single_axis_defect1 ha h1)

end
end Brent.Paper2.Nonlinear.Agent94MarkedDefect0
