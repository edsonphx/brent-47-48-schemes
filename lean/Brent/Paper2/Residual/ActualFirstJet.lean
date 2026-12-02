import Brent.Paper2.Nonlinear.FirstJetTrace
import Brent.Paper2.Nonlinear.FirstJetCrossPhysical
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
  FirstJetTraceFactors.traceM_nonzero_of_traceCommon p graph_open.physical traceCommon_ne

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
    ratioD_ne traceCommon_ne
    ActualOddElimination.etaDen_nonzero i

theorem actual_Q_nonzero : (Q b).det≠0 :=
  ((Matrix.isUnit_iff_isUnit_det _).mp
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


/-- The original physical normalized even graph weights, evaluated
at the exact rational mark. This is a nonvanishing certificate,
not an inference of a generic zero from a sample. -/
theorem anchor_even_spectrum :
    ∀ i j : Fin 4, i≠j →
      FirstJetNormalizedDiagonal.evenWeight p₀ i≠
      FirstJetNormalizedDiagonal.evenWeight p₀ j := by
  decide

theorem evenWeight_regular (i : Fin 4) :
    At ctx (FirstJetNormalizedDiagonal.evenWeight p i)
      (FirstJetNormalizedDiagonal.evenWeight p₀ i) := by
  unfold FirstJetNormalizedDiagonal.evenWeight
  exact RegularAt.div ctx (physical_regular 0 0 i i).2
    (physical_regular 0 1 i i).2 (by fin_cases i <;> decide)

/-- Simple spectrum is proved on the actual moving source, by
lifting each of the six nonzero rational spectral differences. -/
theorem actual_even_spectrum :
    Function.Injective (FirstJetNormalizedDiagonal.evenWeight p) := by
  intro i j h
  by_contra hij
  have hn := ne_of_regular
    (RegularAt.sub ctx (evenWeight_regular i) (evenWeight_regular j))
    (sub_ne_zero.mpr (anchor_even_spectrum i j hij))
  exact hn (sub_eq_zero.mpr h)

/-- The actual D-scaled derivative of the graph reference, using
the same first-order ruling velocity and trace selector as oddDot. -/
def actualReferenceDot (g : Fin 2) : M4 (K:=K) :=
  CubicBalance.blockAt
    (FirstJetTrace.scaledEvenDot b (PhysicalReference.rulingRatio b) 1) g g

/-- Quotient-rule derivative of the normalized even graph slice.
The constant normalizer and its derivative are not confused. -/
def actualEvenNormalizedDot (g : Fin 2) : M4 (K:=K) :=
  (CubicBalance.blockAt
      (FirstJetTrace.scaledEvenDot b (PhysicalReference.rulingRatio b) 0) g g-
    FirstJetNormalizedDiagonal.evenDiag p*actualReferenceDot g)*
    FirstJetNormalizedDiagonal.invDiag p

/-- Only the first-order cross equations remain for the full
odd--odd jet. The diagonal identities and simple spectrum are
both discharged over the actual moving formal source. -/
theorem actual_full_odd_jet
    (hx : FirstJetNormalizedDiagonal.CrossJet b
      (PhysicalReference.rulingRatio b) actualReferenceDot actualEvenNormalizedDot)
    (g : Fin 2) :
    FirstJetNormalizedDiagonal.commutatorDotAt b
      (PhysicalReference.rulingRatio b) actualReferenceDot g=0 :=
  FirstJetNormalizedDiagonal.full_odd_derivative b
    (PhysicalReference.rulingRatio b) actualReferenceDot actualEvenNormalizedDot
    hx actual_even_spectrum (actual_diagonal_zero actualReferenceDot) g

/-- The cross-tangent premise is supplied by the exact physical
polynomial identities, with all denominator hypotheses discharged
on the actual moving source. -/
theorem actual_cross_jet :
    FirstJetNormalizedDiagonal.CrossJet b
      (PhysicalReference.rulingRatio b) actualReferenceDot actualEvenNormalizedDot :=
  FirstJetCrossPhysical.cross_jet b graph_open _ ratio_binding
    (ne_of_regular s_regular (by decide))
    (ne_of_regular r_regular (by decide))
    ratioD_ne traceCommon_ne ActualOddElimination.etaDen_nonzero

/-- Full normalized odd--odd first jet, without an external
cross-tangent or simple-spectrum hypothesis. -/
theorem actual_odd_jet_zero (g : Fin 2) :
    FirstJetNormalizedDiagonal.commutatorDotAt b
      (PhysicalReference.rulingRatio b) actualReferenceDot g=0 :=
  actual_full_odd_jet actual_cross_jet g

/-- Unscaled derivative of the actual even normalizing slice in
the fixed vertex frame, not an independently chosen matrix. -/
def vertexReferenceDot (g : Fin 2) : M4 (K:=K) :=
  CubicBalance.blockAt
    (FirstJetTrace.evenTransformedDot b (PhysicalReference.rulingRatio b) 1) g g

/-- Actual quotient derivative. The right normalizer moves in the
opposite parity block. Both unscaled terms are retained. -/
def vertexOddNormalizedDot (h g : Fin 2) : M4 (K:=K) :=
  (CubicBalance.blockAt
      (FirstJetPath.transformedDot b (PhysicalReference.rulingRatio b) h) g (1-g)-
    FirstJetNormalizedDiagonal.Ndiag p h*vertexReferenceDot (1-g))*
    FirstJetNormalizedDiagonal.invDiag p

private theorem block_smul_jet (a : K) (M : M8 (K:=K)) (g k : Fin 2) :
    CubicBalance.blockAt (a • M) g k=a • CubicBalance.blockAt M g k := by
  ext i j
  rfl

theorem vertexReferenceDot_scaled (g : Fin 2) :
    EtaDivisionData.etaDen p • vertexReferenceDot g=actualReferenceDot g := by
  unfold vertexReferenceDot actualReferenceDot
  rw [← block_smul_jet,actual_even_transformed_binding]

/-- The archive factor multiplies the entire quotient derivative
including the derivative of the normalizer. -/
theorem vertexOddNormalizedDot_scaled (h g : Fin 2) :
    EtaDivisionData.etaDen p • vertexOddNormalizedDot h g=
      FirstJetNormalizedDiagonal.normalizedDot b
        (PhysicalReference.rulingRatio b) actualReferenceDot h g := by
  unfold vertexOddNormalizedDot FirstJetNormalizedDiagonal.normalizedDot
  rw [← Matrix.smul_mul,smul_sub,← Matrix.mul_smul,vertexReferenceDot_scaled,
    ← block_smul_jet,actual_transformed_binding]

/-- Leibniz derivative of the unscaled normalized odd commutator
at the actual vertex. The same moving reference is used in all
four products. -/
def vertexOddCommutatorDot (g : Fin 2) : M4 (K:=K) :=
  vertexOddNormalizedDot 0 g*FirstJetNormalizedDiagonal.Ndiag p 1+
    FirstJetNormalizedDiagonal.Ndiag p 0*vertexOddNormalizedDot 1 (1-g)-
    vertexOddNormalizedDot 1 g*FirstJetNormalizedDiagonal.Ndiag p 0-
    FirstJetNormalizedDiagonal.Ndiag p 1*vertexOddNormalizedDot 0 (1-g)

theorem vertexOddCommutatorDot_scaled (g : Fin 2) :
    EtaDivisionData.etaDen p • vertexOddCommutatorDot g=
      FirstJetNormalizedDiagonal.commutatorDotAt b
        (PhysicalReference.rulingRatio b) actualReferenceDot g := by
  have hl (h k e : Fin 2) :
      EtaDivisionData.etaDen p •
        (vertexOddNormalizedDot h e*FirstJetNormalizedDiagonal.Ndiag p k)=
      FirstJetNormalizedDiagonal.normalizedDot b
        (PhysicalReference.rulingRatio b) actualReferenceDot h e*
        FirstJetNormalizedDiagonal.Ndiag p k := by
    rw [← Matrix.smul_mul,vertexOddNormalizedDot_scaled]
  have hr (h k e : Fin 2) :
      EtaDivisionData.etaDen p •
        (FirstJetNormalizedDiagonal.Ndiag p k*vertexOddNormalizedDot h e)=
      FirstJetNormalizedDiagonal.Ndiag p k*
        FirstJetNormalizedDiagonal.normalizedDot b
          (PhysicalReference.rulingRatio b) actualReferenceDot h e := by
    rw [← Matrix.mul_smul,vertexOddNormalizedDot_scaled]
  simp only [vertexOddCommutatorDot,FirstJetNormalizedDiagonal.commutatorDotAt,
    smul_sub,smul_add,hl,hr]

/-- All entries of both unscaled physical diagonal parity blocks
vanish. No extra ruling, cross-jet, or spectral hypothesis remains
in this transport step. -/
theorem vertex_odd_commutator_zero (g : Fin 2) :
    vertexOddCommutatorDot g=0 := by
  have hz := (vertexOddCommutatorDot_scaled g).trans (actual_odd_jet_zero g)
  ext i j
  have he := congrArg (fun M : M4 (K:=K) => M i j) hz
  simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at he
  exact (mul_eq_zero.mp he).resolve_left ActualOddElimination.etaDen_nonzero

/-- Actual unscaled even quotient derivative in the same vertex
frame as vertexOddNormalizedDot. -/
def vertexEvenNormalizedDot (g : Fin 2) : M4 (K:=K) :=
  (CubicBalance.blockAt
      (FirstJetTrace.evenTransformedDot b (PhysicalReference.rulingRatio b) 0) g g-
    FirstJetNormalizedDiagonal.evenDiag p*vertexReferenceDot g)*
    FirstJetNormalizedDiagonal.invDiag p

theorem vertexEvenNormalizedDot_scaled (g : Fin 2) :
    EtaDivisionData.etaDen p • vertexEvenNormalizedDot g=
      actualEvenNormalizedDot g := by
  unfold vertexEvenNormalizedDot actualEvenNormalizedDot
  rw [← Matrix.smul_mul,smul_sub,← Matrix.mul_smul,vertexReferenceDot_scaled,
    ← block_smul_jet,actual_even_transformed_binding]

/-- All four cross matrix derivatives before archive scaling.
The actual moving even quotient is used in both parity blocks. -/
theorem vertex_cross_jet (h g : Fin 2) :
    FirstJetNormalizedDiagonal.evenDiag p*vertexOddNormalizedDot h g-
      vertexOddNormalizedDot h g*FirstJetNormalizedDiagonal.evenDiag p=
    FirstJetNormalizedDiagonal.Ndiag p h*vertexEvenNormalizedDot (1-g)-
      vertexEvenNormalizedDot g*FirstJetNormalizedDiagonal.Ndiag p h := by
  have hlo : EtaDivisionData.etaDen p •
      (FirstJetNormalizedDiagonal.evenDiag p*vertexOddNormalizedDot h g)=
      FirstJetNormalizedDiagonal.evenDiag p*
        FirstJetNormalizedDiagonal.normalizedDot b
          (PhysicalReference.rulingRatio b) actualReferenceDot h g := by
    rw [← Matrix.mul_smul,vertexOddNormalizedDot_scaled]
  have hro : EtaDivisionData.etaDen p •
      (vertexOddNormalizedDot h g*FirstJetNormalizedDiagonal.evenDiag p)=
      FirstJetNormalizedDiagonal.normalizedDot b
        (PhysicalReference.rulingRatio b) actualReferenceDot h g*
        FirstJetNormalizedDiagonal.evenDiag p := by
    rw [← Matrix.smul_mul,vertexOddNormalizedDot_scaled]
  have hle : EtaDivisionData.etaDen p •
      (FirstJetNormalizedDiagonal.Ndiag p h*vertexEvenNormalizedDot (1-g))=
      FirstJetNormalizedDiagonal.Ndiag p h*actualEvenNormalizedDot (1-g) := by
    rw [← Matrix.mul_smul,vertexEvenNormalizedDot_scaled]
  have hre : EtaDivisionData.etaDen p •
      (vertexEvenNormalizedDot g*FirstJetNormalizedDiagonal.Ndiag p h)=
      actualEvenNormalizedDot g*FirstJetNormalizedDiagonal.Ndiag p h := by
    rw [← Matrix.smul_mul,vertexEvenNormalizedDot_scaled]
  have hz : EtaDivisionData.etaDen p •
      (FirstJetNormalizedDiagonal.evenDiag p*vertexOddNormalizedDot h g-
        vertexOddNormalizedDot h g*FirstJetNormalizedDiagonal.evenDiag p)=
      EtaDivisionData.etaDen p •
        (FirstJetNormalizedDiagonal.Ndiag p h*vertexEvenNormalizedDot (1-g)-
          vertexEvenNormalizedDot g*FirstJetNormalizedDiagonal.Ndiag p h) := by
    simp only [smul_sub,hlo,hro,hle,hre]
    exact actual_cross_jet h g
  ext i j
  have he := congrArg (fun M : M4 (K:=K) => M i j) hz
  simp only [Matrix.smul_apply,smul_eq_mul] at he
  exact mul_left_cancel₀ ActualOddElimination.etaDen_nonzero he

/-- The trace selector holds for the unscaled, moving normalizing
reference, not just the archived numerator. -/
theorem vertex_trace_tangent :
    ∑ i : Fin 4, (vertexReferenceDot 0 i i-vertexReferenceDot 1 i i)/
      PhysicalSource.E p 1 i=0 := by
  have hscaled (g : Fin 2) (i : Fin 4) :
      EtaDivisionData.etaDen p*vertexReferenceDot g i i=
        actualReferenceDot g i i := by
    have he := congrArg (fun M : M4 (K:=K) => M i i)
      (vertexReferenceDot_scaled g)
    simpa only [Matrix.smul_apply,smul_eq_mul] using he
  have h := actual_trace_tangent
  change (∑ i : Fin 4, (actualReferenceDot 0 i i-actualReferenceDot 1 i i)/
    PhysicalSource.E p 1 i)=0 at h
  have hz : EtaDivisionData.etaDen p*
      (∑ i : Fin 4, (vertexReferenceDot 0 i i-vertexReferenceDot 1 i i)/
        PhysicalSource.E p 1 i)=0 := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i : Fin 4, (EtaDivisionData.etaDen p*vertexReferenceDot 0 i i-
          EtaDivisionData.etaDen p*vertexReferenceDot 1 i i)/
            PhysicalSource.E p 1 i := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by
        simp only [hscaled]
        exact h
  exact (mul_eq_zero.mp hz).resolve_left ActualOddElimination.etaDen_nonzero

/-- Determinant balance for the actual unscaled normalizer jet. -/
theorem vertex_det_tangent :
    (SmallDet.det4 (FirstJetPath.dj (Matrix.diagonal (PhysicalSource.E p 1))
      (vertexReferenceDot 0))).snd-
    (SmallDet.det4 (FirstJetPath.dj (Matrix.diagonal (PhysicalSource.E p 1))
      (vertexReferenceDot 1))).snd=0 := by
  rw [FirstJetTrace.det_jet_diagonal _ _ E1_ne,
    FirstJetTrace.det_jet_diagonal _ _ E1_ne,← mul_sub]
  have h := vertex_trace_tangent
  simp only [sub_div,Finset.sum_sub_distrib] at h
  rw [h,mul_zero]

/-- Constant point of the actual first-order family, in the same
fixed vertex gauge as the two transformed derivative identities. -/
theorem actual_diagonal_base (h : Fin 4) :
    mix2 (ActualDonorCompatibility.Vpair b h*(gauge b).J)
      (receiving (EtaArchive.actualSource b) (FirstJetPath.diagonalInput b)) h=
      OriginalTotal.shiftFromPhysical p h :=
  FirstJetPath.transformed_diagonal b graph_open actual_Q_nonzero h

end
end Brent.Paper2.Residual.ActualFirstJet
