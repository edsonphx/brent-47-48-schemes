import Brent.Paper2.Nonlinear.Agent137GraphCertificateClosure
import Brent.Paper2.Nonlinear.Agent57GraphAxisSymmetry
import Brent.Paper2.Nonlinear.FirstJetCrossPhysical
import Brent.Paper2.Nonlinear.FirstJetTrace

/-! The exact physical cross and trace first jets on the selected
characteristic-zero graph component. Scalar regularity is proved
on the original six physical coordinates; residue evaluations are
used only to establish units. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphPhysicalFirstJet
open scoped BigOperators
open PhysicalSource GraphReflection DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient FirstJetPhysical
open Agent27RankSource (anchor E)
open Agent31GraphRankLocal (L context regular_ne)
open Agent31GraphRankPhysical (physicalBase)
open Agent137GraphCertificate (originalAt)
open ModularRegularAt
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => (physicalBase o).physical
local notation "p₀" => anchor.physical

local macro "reg" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact ModularRegularAt.zero _
    | exact ModularRegularAt.one _
    | apply ModularRegularAt.nat
    | apply ModularRegularAt.int
    | apply ModularRegularAt.add
    | apply ModularRegularAt.sub
    | apply ModularRegularAt.neg
    | apply ModularRegularAt.mul
    | apply ModularRegularAt.pow
    | decide))

theorem graph_open : GraphOpen b :=
  (Agent57GraphAxis.physical_graph_chart o 0 b.A⁻¹).graph

theorem physical_w_regular : At (context o) p.w p₀.w :=
  Agent137GraphCertificate.MovedRegular.w_regular (context o) 0 b (originalAt o)

theorem traceCommon_regular :
    At (context o) (traceCommon p) (traceCommon p₀) := by
  have hA := (originalAt o).A
  have hT := (originalAt o).T
  have hz := (originalAt o).z
  have hw := physical_w_regular o
  simp [traceCommon,PhysicalSource.W,PhysicalSource.L]
  reg

theorem traceCommon_nonzero : traceCommon p≠0 :=
  regular_ne o (traceCommon_regular o) (by decide)

theorem traceM_regular : At (context o) (traceM p) (traceM p₀) := by
  have hA := (originalAt o).A
  have hT := (originalAt o).T
  have hz := (originalAt o).z
  have hw := physical_w_regular o
  simp [traceM,traceWeight,FirstJetSlots.m,VN,F,hn,dn,BN,Receiving.tr,
    Receiving.det,PhysicalSource.L,PhysicalSource.W,PhysicalSource.G,
    PhysicalSource.G0,PhysicalSource.k,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ]
  reg

theorem traceM_nonzero : traceM p≠0 :=
  regular_ne o (traceM_regular o) (by decide)

theorem ratioD_regular : At (context o) (ratioD p) (ratioD p₀) := by
  have hA := (originalAt o).A
  have hT := (originalAt o).T
  have hz := (originalAt o).z
  have hw := physical_w_regular o
  simp [ratioD,RulingDeterminant.ratioDen,xN,lvN,F,hn,dn,BN,
    Receiving.tr,Receiving.det,PhysicalSource.L]
  reg

theorem ratioD_nonzero : ratioD p≠0 :=
  regular_ne o (ratioD_regular o) (by decide)

/-- The physical scalar parameter is the actual ruling ratio. -/
theorem ratio_binding :
    ratioD p*PhysicalReference.rulingRatio b=ratioN p := by
  let op := Agent57GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hcancel := ActualRulingRatio.boundary_ruling b op.graph op.donor op.ruling
  have hratio : boundaryRow b (gauge b) 0 0+
      PhysicalReference.rulingRatio b*boundaryRow b (gauge b) 2 0=0 := by
    unfold PhysicalReference.rulingRatio
    field_simp [op.p0]
    linear_combination hcancel
  have hx := xN_ne b op.graph
  have h0 : boundaryRow b (gauge b) 0 0=ellN p/(xN p*lvN p) := by
    rw [boundary_a b op.graph]
    rfl
  have h2 : boundaryRow b (gauge b) 2 0=
      -(p.A*(lvN p+F p*(p.z+1))/lvN p) := by
    rw [boundary_b b op.graph,gauge_lv b op.graph]
    simp only [Matrix.cons_val_zero]
    field_simp [op.graph.oddScalar,op.graph.refl,op.graph.physical.z1]
    ring
  rw [h0,h2] at hratio
  apply sub_eq_zero.mp
  calc
    _ = -(xN p*lvN p)*
        (ellN p/(xN p*lvN p)+PhysicalReference.rulingRatio b*
          (-(p.A*(lvN p+F p*(p.z+1))/lvN p))) := by
      unfold ratioD ratioN RulingDeterminant.ratioDen RulingDeterminant.ratioNum
      field_simp [hx,op.graph.oddScalar]
      ring
    _ = 0 := by rw [hratio,mul_zero]

/-- All four physical cross matrix derivatives on the actual selected
graph component, with no external scalar or tangent premises. -/
theorem cross_jet :
    FirstJetNormalizedDiagonal.CrossJet b (PhysicalReference.rulingRatio b)
      (FirstJetCrossPhysical.referenceDot b (PhysicalReference.rulingRatio b))
      (FirstJetCrossPhysical.evenNormDot b (PhysicalReference.rulingRatio b)) :=
  FirstJetCrossPhysical.cross_jet b (graph_open o) _ (ratio_binding o)
    (regular_ne o (originalAt o).s (by decide))
    (regular_ne o (originalAt o).r (by decide))
    (ratioD_nonzero o) (traceCommon_nonzero o) (traceM_nonzero o)
    (Agent57GraphAxis.graph_etaDen_nonzero o)

theorem physicalTraceM_nonzero : physicalTraceM b≠0 := by
  rw [traceM_binding b (graph_open o) (traceCommon_nonzero o)]
  exact mul_ne_zero
    (traceFactor_nonzero p (graph_open o) rfl
      (regular_ne o (originalAt o).s (by decide))
      (regular_ne o (originalAt o).r (by decide)) (traceCommon_nonzero o))
    (traceM_nonzero o)

theorem reference_entry_nonzero (i : Fin 4) : PhysicalSource.E p 1 i≠0 :=
  E1_nonzero p (graph_open o).physical i
    (graphEntry1_nonzero p i (traceCommon_nonzero o))

/-- The actual determinant trace selector on the graph field. -/
theorem trace_tangent :
    ∑ i : Fin 4, FirstJetTrace.evenDifference
      (FirstJetTrace.scaledEvenDot b (PhysicalReference.rulingRatio b) 1) i/
        PhysicalSource.E p 1 i=0 :=
  FirstJetTrace.trace_selector b _ (physicalTraceM_nonzero o)

theorem determinant_tangent :
    (SmallDet.det4 (FirstJetPath.dj (Matrix.diagonal (PhysicalSource.E p 1))
      (CubicBalance.blockAt (FirstJetTrace.scaledEvenDot b
        (PhysicalReference.rulingRatio b) 1) 0 0))).snd-
    (SmallDet.det4 (FirstJetPath.dj (Matrix.diagonal (PhysicalSource.E p 1))
      (CubicBalance.blockAt (FirstJetTrace.scaledEvenDot b
        (PhysicalReference.rulingRatio b) 1) 1 1))).snd=0 :=
  FirstJetTrace.determinant_tangent b _ (physicalTraceM_nonzero o)
    (reference_entry_nonzero o)

end
end Brent.Paper2.Nonlinear.Receiving.GraphPhysicalFirstJet
