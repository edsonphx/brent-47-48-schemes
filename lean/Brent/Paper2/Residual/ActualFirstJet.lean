import Brent.Paper2.Nonlinear.FirstJetTrace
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
  have hx := xN_ne b u
  have h0 : boundaryRow b (gauge b) 0 0=ellN p/(xN p*lvN p) := by
    rw [boundary_a b u]
    rfl
  have h2 : boundaryRow b (gauge b) 2 0=
      -(p.A*(lvN p+F p*(p.z+1))/lvN p) := by
    rw [boundary_b b u,gauge_lv b u]
    simp only [Matrix.cons_val_zero]
    field_simp [u.oddScalar,u.refl,u.physical.z1]
    ring
  rw [h0,h2] at h
  apply sub_eq_zero.mp
  calc
    _ = -(xN p*lvN p)*
        (ellN p/(xN p*lvN p)+PhysicalReference.rulingRatio b*
          (-(p.A*(lvN p+F p*(p.z+1))/lvN p))) := by
      unfold ratioD ratioN RulingDeterminant.ratioDen RulingDeterminant.ratioNum
      field_simp [hx,u.oddScalar]
      ring
    _ = 0 := by rw [h,mul_zero]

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

theorem physicalTraceM_ne : physicalTraceM b≠0 := by
  rw [traceM_binding b graph_open traceCommon_ne]
  exact mul_ne_zero
    (traceFactor_nonzero p graph_open rfl
      (ne_of_regular s_regular (by decide))
      (ne_of_regular r_regular (by decide)) traceCommon_ne)
    traceM_ne

theorem E1_ne (i : Fin 4) : PhysicalSource.E p 1 i≠0 :=
  E1_nonzero p graph_open.physical i (graphEntry1_nonzero p i traceCommon_ne)

/-- The actual determinant tangent in the physical graph reference. -/
theorem actual_trace_tangent :
    ∑ i : Fin 4, FirstJetTrace.evenDifference
      (FirstJetTrace.scaledEvenDot b (PhysicalReference.rulingRatio b) 1) i/
        PhysicalSource.E p 1 i=0 :=
  FirstJetTrace.trace_selector b _ physicalTraceM_ne

theorem actual_det_tangent :
    (SmallDet.det4 (FirstJetPath.dj (Matrix.diagonal (PhysicalSource.E p 1))
      (CubicBalance.blockAt (FirstJetTrace.scaledEvenDot b
        (PhysicalReference.rulingRatio b) 1) 0 0))).snd-
    (SmallDet.det4 (FirstJetPath.dj (Matrix.diagonal (PhysicalSource.E p 1))
      (CubicBalance.blockAt (FirstJetTrace.scaledEvenDot b
        (PhysicalReference.rulingRatio b) 1) 1 1))).snd=0 :=
  FirstJetTrace.determinant_tangent b _ physicalTraceM_ne E1_ne

theorem actual_even_transformed_binding (h : Fin 2) :
    EtaDivisionData.etaDen p • FirstJetTrace.evenTransformedDot b
      (PhysicalReference.rulingRatio b) h=
        FirstJetTrace.scaledEvenDot b (PhysicalReference.rulingRatio b) h :=
  FirstJetTrace.even_transformed_binding b graph_open
    RelativeActualPair.donor_det_nonzero
    (ne_of_regular r_regular (by decide))
    ActualOddElimination.Lrow_nonzero actual_Q_nonzero
    ActualOddElimination.etaDen_nonzero _ h

end
end Brent.Paper2.Residual.ActualFirstJet
