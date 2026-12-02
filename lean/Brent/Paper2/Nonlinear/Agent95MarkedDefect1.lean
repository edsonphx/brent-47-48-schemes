import Brent.Paper2.Nonlinear.Agent72MarkedOddNumerator

/-! Agent 59: the coefficient of the companion root alone suffices
after the first cross identity. The new physical nonzero test is the
Krylov determinant of the norm-weighted odd generator, not the
ordered-pencil generator. No vanishing is inferred from a residue. -/
namespace Brent.Paper2.Nonlinear.Agent95MarkedDefect1
open Agent33MarkedDescentRoots Agent33MarkedDescentField
open Agent33MarkedDescentNaturality Agent33MarkedDescentChart
open Agent33MarkedDescentFinal
open Agent72MarkedOdd (B C adjNorm defect0 defect1 markedNumerator)
open Residual Receiving
open Receiving.ActualCrossQuotient
open RelativeSourceSubstitution (ctx)
open RelativeSpectralCoordinates (krylov krylov_regular det_unit_of_regular)
noncomputable section
local instance : DecidableEq Extension := Classical.decEq _
local instance : DecidableEq FormalField := Classical.decEq _

/-- The negative norm-weighted odd generator is already the
linear coefficient of the quadratic-root Krylov construction. -/
abbrev G : FM := Agent48WeightedCyclicity.Q
abbrev G0 : RM := Agent48WeightedCyclicity.Q0

/-- Independent exact rational nonvanishing at the actual anchor.
A separate residue replay gives det = 3920 modulo 3943.
The residue is not used to prove a characteristic-zero zero. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_norm_cyclic : (krylov G0).det ≠ 0 := by
  decide

theorem norm_cyclic : IsUnit (krylov G) :=
  det_unit_of_regular ctx
    (krylov_regular ctx Agent48WeightedCyclicity.Q_regular)
    anchor_norm_cyclic

theorem G_binding : G = -(B*inv normMatrix) := rfl

/-- Extract just the first normalized cross commutation, without
consuming either odd defect. -/
theorem cross_commutes_ZB
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0) :
    Commute Z B := by
  let W := Hl*Fref
  let H := Hm*Fref
  let J := Iref*Jl
  let U := N 0*Fref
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
  have hx : CommutatorIdentities.cross H J U=0 := by
    have he : Hm*Jl*N 0=N 0*Jl*Hm := sub_eq_zero.mp hc
    change (Hm*Fref)*(Iref*Jl)*(N 0*Fref)-
      (N 0*Fref)*(Iref*Jl)*(Hm*Fref)=0
    simp only [Agent72MarkedOdd.triple_binding,he,sub_self]
  have h := Agent46FinalTheorem.single_cross W H J U ql (emm-ell)
    ql_nonzero (sub_ne_zero.mpr roots_distinct.symm) hH hWJ hJW hx
  have hu : U=qoActual • (V 2*Fref) := by
    simpa [U,ActualNumerators.oddIndex] using Agent72MarkedOdd.odd_binding 0
  have he := h.eq
  rw [hu,Matrix.mul_smul,Matrix.smul_mul] at he
  have he' := cancel_scalar _ qo_nonzero _ _ he
  change (Hl*Fref)*(V 2*Fref)=(V 2*Fref)*(Hl*Fref) at he'
  rw [Agent72MarkedOdd.pencil_binding,A_binding] at he'
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one] at he'
  exact descend_commute 0 2 (add_right_cancel he')

theorem norm_commutes_B (h : Commute Z B) : Commute normMatrix B := by
  have h2 : Z*Z*B=B*(Z*Z) := by
    calc
      _ = Z*(Z*B) := by noncomm_ring
      _ = Z*(B*Z) := by rw [h.eq]
      _ = (Z*B)*Z := by noncomm_ring
      _ = (B*Z)*Z := by rw [h.eq]
      _ = _ := by noncomm_ring
  show normMatrix*B=B*normMatrix
  simp only [normMatrix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,h.eq,h2]

theorem norm_commutes_Z : Commute normMatrix Z := by
  show normMatrix*Z=Z*normMatrix
  simp only [normMatrix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  rw [mul_assoc Z Z Z]

theorem G_commutes_B (h : Commute Z B) : Commute G B := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix B
    norm_nonzero (norm_commutes_B h)
  show G*B=B*G
  rw [G_binding,neg_mul,mul_neg,mul_assoc,hi.eq]

theorem G_commutes_Z (h : Commute Z B) : Commute G Z := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix Z
    norm_nonzero norm_commutes_Z
  show G*Z=Z*G
  rw [G_binding,neg_mul,mul_neg]
  congr 1
  calc
    (B*inv normMatrix)*Z = B*(inv normMatrix*Z) := by noncomm_ring
    _ = B*(Z*inv normMatrix) := by rw [hi.eq]
    _ = (B*Z)*inv normMatrix := by noncomm_ring
    _ = (Z*B)*inv normMatrix := by rw [h.eq]
    _ = _ := by noncomm_ring

/-- The exact denominator-cleared coefficient becomes a single
ordinary commutator over the original marked formal field. -/
theorem defect1_exact (h : Commute Z B) :
    defect1=normMatrix.det • (C*G-G*C) := by
  have hi := Agent65CyclicClosure.inverse_commutes normMatrix B
    norm_nonzero (norm_commutes_B h)
  -- Factor the common scalar before normalizing the additive
  -- commutator. Additive normalization alone must not treat a
  -- scalar multiple of a negative matrix as an unrelated atom.
  calc
    defect1 = normMatrix.det •
        (B*inv normMatrix*C-C*inv normMatrix*B) := by
      rw [defect1,adjNorm,ActualReceiverRemainder.adj_eq_scaled _ norm_nonzero]
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    _ = normMatrix.det • (B*inv normMatrix*C-C*(B*inv normMatrix)) := by
      rw [mul_assoc C (inv normMatrix) B,hi.eq]
    _ = normMatrix.det • (C*G-G*C) := by
      apply congrArg (fun T : FM => normMatrix.det • T)
      rw [G_binding,mul_neg,neg_mul]
      abel

theorem G_commutes_C_of_defect1 (h : Commute Z B) (hd : defect1=0) :
    Commute G C := by
  rw [defect1_exact h] at hd
  have hz : C*G-G*C=0 := by
    ext i j
    have he := congrFun (congrFun hd i) j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at he
    exact (mul_eq_zero.mp he).resolve_left norm_nonzero
  exact (sub_eq_zero.mp hz).symm

/-- Cyclicity of G simultaneously removes both remaining normalized
commutations. In particular there is no need for a D0 certificate. -/
theorem commutes_of_defect1 (h : Commute Z B) (hd : defect1=0) :
    Commute B C ∧ Commute Z C := by
  have hC := G_commutes_C_of_defect1 h hd
  exact ⟨Agent65CyclicClosure.cyclic_centralizer_commutes G B C
    norm_cyclic (G_commutes_B h) hC,
    Agent65CyclicClosure.cyclic_centralizer_commutes G Z C
      norm_cyclic (G_commutes_Z h) hC⟩

/-- Exact characterization of the remaining physical condition.
The converse uses the original unweighted cyclic generator, not
a new anchor test or a specialization of a vanishing identity. -/
theorem defect1_iff_original_commute (h : Commute Z B) :
    defect1=0 ↔ Commute B C := by
  constructor
  · intro hd
    exact (commutes_of_defect1 h hd).1
  · intro hBC
    have hZC : Commute Z C :=
      ActualReceiverCyclic.remaining_cross h hBC
    have h2 : Z*Z*C=C*(Z*Z) := by
      simpa only [pow_two] using (hZC.pow_left 2).eq
    have hNC : Commute normMatrix C := by
      show normMatrix*C=C*normMatrix
      simp only [normMatrix,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
        Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,hZC.eq,h2]
    have hiC := Agent65CyclicClosure.inverse_commutes normMatrix C
      norm_nonzero hNC
    rw [defect1_exact h]
    have hGC : Commute G C := by
      show G*C=C*G
      rw [G_binding,neg_mul,mul_neg]
      congr 1
      calc
        (B*inv normMatrix)*C = B*(inv normMatrix*C) := by noncomm_ring
        _ = B*(C*inv normMatrix) := by rw [hiC.eq]
        _ = (B*C)*inv normMatrix := by noncomm_ring
        _ = (C*B)*inv normMatrix := by rw [hBC.eq]
        _ = _ := by noncomm_ring
    rw [← hGC.eq,sub_self,smul_zero]

/-- A relation between the actual two coefficient matrices, with
only the first cross and the newly recovered second cross needed. -/
theorem defect0_eq_Z_defect1 (hB : Commute Z B) (hC : Commute Z C) :
    defect0=Z*defect1 := by
  rw [defect0,defect1,Matrix.mul_sub]
  calc
    B*Z*adjNorm*C-C*Z*adjNorm*B =
        Z*B*adjNorm*C-Z*C*adjNorm*B := by rw [← hB.eq,← hC.eq]
    _ = _ := by noncomm_ring

theorem defect0_of_cross_defect1
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (hd : defect1=0) : defect0=0 := by
  have h := cross_commutes_ZB hc
  rw [defect0_eq_Z_defect1 h (commutes_of_defect1 h hd).2,hd,mul_zero]

theorem marked_odd_of_cross_defect1
    (hc : CommutatorIdentities.cross Hm Jl (N 0)=0)
    (hd : defect1=0) :
    CommutatorIdentities.odd (N 0) (N 1) Jl=0 :=
  Agent72MarkedOdd.marked_odd_of_coefficients
    (defect0_of_cross_defect1 hc hd) hd

/-- The one generic axis and the companion-root coefficient suffice;
the constant coefficient and the second cross family are eliminated.
The actual axis and D1 vanishing remain mathematical obligations. -/
theorem dimension_rank_of_single_axis_defect1
    (ha : Agent66Completion.SingleAxis) (hd : defect1=0) :
    ringKrullDim DPS48LocalRing=151 ∧ actualJacobian.rank=2153 := by
  have hz : Commute Z B := cross_commutes_ZB
    (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha))
  -- Both commutators are already over the original formal field.
  -- Do not lift back to the ordered-root field and invoke a second
  -- independent weighted-pencil Krylov certificate.
  exact ActualReceiverFinalComposition.dimension_and_rank_of_two_commutes
    hz (commutes_of_defect1 hz hd).1

end
end Brent.Paper2.Nonlinear.Agent95MarkedDefect1
