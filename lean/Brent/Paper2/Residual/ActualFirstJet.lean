import Brent.Paper2.Nonlinear.FirstJetPath
import Brent.Paper2.Residual.ActualOddElimination
import Brent.Paper2.Residual.ActualRulingBinding

/-! Discharge the scalar regularity and ruling hypotheses of the
four physical odd-diagonal first-jet identities on the actual moving
formal source. The rational mark is used only for nonzero tests. -/
namespace Brent.Paper2.Residual.ActualFirstJet
open Nonlinear Receiving RegularAt
open PhysicalSource GraphReflection DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient FirstJetPhysical
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (movingBase moving_marked ne_of_regular)
open RelativeMovingRegular
open scoped BigOperators
noncomputable section

local notation "b" => movingBase
local notation "b₀" => Receiving.anchorBase
local notation "p" => movingBase.physical
local notation "p₀" => Receiving.anchorBase.physical

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | decide))

theorem graph_open : GraphOpen b :=
  ActualReflectedTarget.graphOpen b moving_marked

theorem traceCommon_regular : At ctx (traceCommon p) (traceCommon p₀) := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hw := w_regular
  simp [traceCommon,PhysicalSource.W,PhysicalSource.L]
  reg

theorem traceCommon_ne : traceCommon p≠0 :=
  ne_of_regular traceCommon_regular (by decide)

theorem traceM_regular : At ctx (traceM p) (traceM p₀) := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hw := w_regular
  simp [traceM,traceWeight,FirstJetSlots.m,VN,F,hn,dn,BN,Receiving.tr,
    Receiving.det,PhysicalSource.L,PhysicalSource.W,PhysicalSource.G,
    PhysicalSource.G0,PhysicalSource.k,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ]
  reg

theorem traceM_ne : traceM p≠0 :=
  ne_of_regular traceM_regular (by decide)

theorem ratioD_regular : At ctx (ratioD p) (ratioD p₀) := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hw := w_regular
  simp [ratioD,RulingDeterminant.ratioDen,xN,lvN,F,hn,dn,BN,
    Receiving.tr,Receiving.det,PhysicalSource.L]
  reg

theorem ratioD_ne : ratioD p≠0 :=
  ne_of_regular ratioD_regular (by decide)

/-- The scalar ratio is that of the actual ruling vector, not an
independently introduced graph parameter. -/
theorem ratio_binding :
    ratioD p*PhysicalReference.rulingRatio b=ratioN p := by
  have u := graph_open
  have h := ActualRulingBinding.scalar_ratio
  rw [boundary_a b u,boundary_b b u,gauge_lv b u] at h
  simp only [Matrix.cons_val_zero] at h
  have hx := xN_ne b u
  unfold ratioD ratioN RulingDeterminant.ratioDen RulingDeterminant.ratioNum
  field_simp [hx,u.oddScalar,u.refl,u.physical.z1] at h
  linear_combination -h

/-- All four scalar identities of the physical C195 first jet,
instantiated over the fraction field of the moving formal source.
There are no external graph-open, ratio, or denominator assumptions. -/
theorem actual_first_jet (i : Fin 4) :
    physicalResidual b (PhysicalReference.rulingRatio b) i=0 :=
  physical_first_jet b graph_open _ ratio_binding
    (ne_of_regular s_regular (by decide))
    (ne_of_regular r_regular (by decide))
    ratioD_ne traceCommon_ne traceM_ne
    ActualOddElimination.etaDen_nonzero i

theorem actual_Q_nonzero : (Q b).det≠0 :=
  (Matrix.isUnit_iff_isUnit_det.mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      RelativeReceivingRoot.Q_regular (by decide))).ne_zero

/-- The original fixed-graph odd slice derivative, with the
actual normalized ruling and actual archived eta correction. -/
theorem actual_transformed_binding (h : Fin 2) :
    EtaDivisionData.etaDen p • FirstJetPath.transformedDot b
      (PhysicalReference.rulingRatio b) h=
        FirstJetNormalizedDiagonal.oddDot b (PhysicalReference.rulingRatio b) h :=
  FirstJetPath.transformed_binding b graph_open
    RelativeActualPair.donor_det_nonzero
    (ne_of_regular r_regular (by decide))
    ActualOddElimination.Lrow_nonzero actual_Q_nonzero
    ActualOddElimination.etaDen_nonzero _ h

/-- All four diagonal entries of the scaled normalized odd
commutator derivative. The derivative of the normalizer is
arbitrary: cancellation has been checked algebraically. -/
theorem actual_diagonal_zero (Rdot : Fin 2 → M4 (K:=K)) (i : Fin 4) :
    FirstJetNormalizedDiagonal.commutatorDot b
      (PhysicalReference.rulingRatio b) Rdot i i=0 := by
  rw [FirstJetNormalizedDiagonal.commutator_diagonal_binding,
    actual_first_jet,zero_mul]

end
end Brent.Paper2.Residual.ActualFirstJet
