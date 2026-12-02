import Brent.Paper2.Nonlinear.FirstJetCrossPhysical
import Brent.Paper2.Nonlinear.GraphAxisSymmetry

/-! The original physical first-jet identities on each selected graph
component. Scalar units are proved in the existing regular localization;
the cross and trace identities come from exact characteristic-zero
polynomial certificates, independently of the modular rank calculation. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphPhysicalFirstJet
open PhysicalSource GraphReflection DonorDivisionBoundary
open FirstJetSlots FirstJetCoefficient FirstJetPhysical
open RankSource RankPhysical ModularRegularAt
open RankGraph GraphRankLocal GraphRankPhysical
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (GraphRankLocal.L o) := Classical.decEq _
set_option maxHeartbeats 0

local macro "scalar_regular" : tactic =>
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

theorem traceCommon_regular :
    At (ctx o) (traceCommon base.physical) (traceCommon anchor.physical) := by
  have hA := RankPhysical.A_regular o
  have hT := RankPhysical.T_regular o
  have hz := RankPhysical.z_regular o
  have hw := RankPhysical.w_regular o
  simp [traceCommon,PhysicalSource.W,PhysicalSource.L]
  scalar_regular

theorem traceM_regular :
    At (ctx o) (traceM base.physical) (traceM anchor.physical) := by
  have hA := RankPhysical.A_regular o
  have hT := RankPhysical.T_regular o
  have hz := RankPhysical.z_regular o
  have hw := RankPhysical.w_regular o
  simp [traceM,traceWeight,FirstJetSlots.m,VN,GraphReflection.F,hn,dn,BN,Receiving.tr,
    Receiving.det,PhysicalSource.L,PhysicalSource.W,PhysicalSource.G,
    PhysicalSource.G0,PhysicalSource.k,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ]
  scalar_regular

theorem ratioD_regular :
    At (ctx o) (ratioD base.physical) (ratioD anchor.physical) := by
  have hA := RankPhysical.A_regular o
  have hT := RankPhysical.T_regular o
  have hz := RankPhysical.z_regular o
  have hw := RankPhysical.w_regular o
  simp [ratioD,RulingDeterminant.ratioDen,xN,lvN,GraphReflection.F,hn,dn,BN,
    Receiving.tr,Receiving.det,PhysicalSource.L]
  scalar_regular

section Naturality
variable {F G : Type*} [Field F] [Field G] [CharZero F] [CharZero G]
  [DecidableEq F] [DecidableEq G]
variable (f : F →+* G) (p : PhysicalSource.Base F)

theorem traceCommon_map :
    traceCommon (GraphRankPhysical.mapPhysical f p)=f (traceCommon p) := by
  simp [traceCommon,PhysicalSource.W,PhysicalSource.L,GraphRankPhysical.mapPhysical]

theorem traceM_map :
    traceM (GraphRankPhysical.mapPhysical f p)=f (traceM p) := by
  simp [traceM,traceWeight,FirstJetSlots.m,VN,GraphReflection.F,hn,dn,BN,Receiving.tr,
    Receiving.det,PhysicalSource.L,PhysicalSource.W,PhysicalSource.G,
    PhysicalSource.G0,PhysicalSource.k,Matrix.add_apply,Matrix.smul_apply,
    Matrix.one_apply,smul_eq_mul,Fin.sum_univ_succ,GraphRankPhysical.mapPhysical]

theorem ratioD_map :
    ratioD (GraphRankPhysical.mapPhysical f p)=f (ratioD p) := by
  simp [ratioD,RulingDeterminant.ratioDen,xN,lvN,GraphReflection.F,hn,dn,BN,
    Receiving.tr,Receiving.det,PhysicalSource.L,GraphRankPhysical.mapPhysical]
end Naturality

theorem traceCommon_nonzero : traceCommon (physicalBase o).physical≠0 := by
  rw [physicalBase,GraphRankPhysical.physical_map,traceCommon_map]
  exact GraphAxis.mapped_ne (baseFieldMap o) _
    (OrderedCoverPhysicalUnits.generic_ne (traceCommon_regular o) (by decide))

theorem traceM_nonzero : traceM (physicalBase o).physical≠0 := by
  rw [physicalBase,GraphRankPhysical.physical_map,traceM_map]
  exact GraphAxis.mapped_ne (baseFieldMap o) _
    (OrderedCoverPhysicalUnits.generic_ne (traceM_regular o) (by decide))

theorem ratioD_nonzero : ratioD (physicalBase o).physical≠0 := by
  rw [physicalBase,GraphRankPhysical.physical_map,ratioD_map]
  exact GraphAxis.mapped_ne (baseFieldMap o) _
    (OrderedCoverPhysicalUnits.generic_ne (ratioD_regular o) (by decide))

theorem s_nonzero : (physicalBase o).physical.s≠0 :=
  GraphAxis.mapped_ne (baseFieldMap o) _
    (OrderedCoverPhysicalUnits.generic_ne (RankPhysical.s_regular o) (by decide))

theorem r_nonzero : (physicalBase o).physical.r≠0 :=
  GraphAxis.mapped_ne (baseFieldMap o) _
    (OrderedCoverPhysicalUnits.r_nonzero o)

/-- The physical scalar ratio is the actual ruling ratio. No free
first-order direction is substituted for the archived ruling vector. -/
theorem ratio_binding :
    ratioD (physicalBase o).physical*PhysicalReference.rulingRatio (physicalBase o)=
      ratioN (physicalBase o).physical := by
  let b := physicalBase o
  let p := b.physical
  let u := GraphAxis.physical_graph_open o
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have h : boundaryRow b (gauge b) 0 0+
      PhysicalReference.rulingRatio b*boundaryRow b (gauge b) 2 0=0 :=
    ActualDonorCancellation.actual_boundary_ratio b u op.donor op.ruling op.p0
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

/-- All four normalized cross derivatives hold on the actual graph
field, without a residual mixed, diagonal, or axis hypothesis. -/
theorem actual_cross_jet :
    FirstJetNormalizedDiagonal.CrossJet (physicalBase o)
      (PhysicalReference.rulingRatio (physicalBase o))
      (FirstJetCrossPhysical.referenceDot (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o)))
      (FirstJetCrossPhysical.evenNormDot (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o))) :=
  FirstJetCrossPhysical.cross_jet (physicalBase o)
    (GraphAxis.physical_graph_open o) _ (ratio_binding o)
    (s_nonzero o) (r_nonzero o) (ratioD_nonzero o)
    (traceCommon_nonzero o) (traceM_nonzero o) (GraphAxis.graph_etaDen_nonzero o)

/-- The four scalar odd-commutator identities use the original
physical correction and the same trace selector as the cross jet. -/
theorem actual_first_jet (i : Fin 4) :
    physicalResidual (physicalBase o)
      (PhysicalReference.rulingRatio (physicalBase o)) i=0 :=
  physical_first_jet (physicalBase o) (GraphAxis.physical_graph_open o) _
    (ratio_binding o) (s_nonzero o) (r_nonzero o) (ratioD_nonzero o)
    (traceCommon_nonzero o) (traceM_nonzero o) (GraphAxis.graph_etaDen_nonzero o) i

theorem physicalTraceM_nonzero : physicalTraceM (physicalBase o)≠0 := by
  rw [traceM_binding (physicalBase o) (GraphAxis.physical_graph_open o)
    (traceCommon_nonzero o)]
  exact mul_ne_zero
    (traceFactor_nonzero (physicalBase o).physical
      (GraphAxis.physical_graph_open o) rfl (s_nonzero o) (r_nonzero o)
      (traceCommon_nonzero o)) (traceM_nonzero o)

theorem E1_nonzero (i : Fin 4) : PhysicalSource.E (physicalBase o).physical 1 i≠0 :=
  FirstJetPhysical.E1_nonzero (physicalBase o).physical
    (GraphAxis.physical_graph_open o).physical i
    (graphEntry1_nonzero _ i (traceCommon_nonzero o))

/-- Exact determinant balance for the moving normalizing reference.
The source has characteristic zero; the modular mark supplies units only. -/
theorem actual_det_tangent :
    (SmallDet.det4 (FirstJetPath.dj
      (Matrix.diagonal (PhysicalSource.E (physicalBase o).physical 1))
      (CubicBalance.blockAt (FirstJetTrace.scaledEvenDot (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o)) 1) 0 0))).snd-
    (SmallDet.det4 (FirstJetPath.dj
      (Matrix.diagonal (PhysicalSource.E (physicalBase o).physical 1))
      (CubicBalance.blockAt (FirstJetTrace.scaledEvenDot (physicalBase o)
        (PhysicalReference.rulingRatio (physicalBase o)) 1) 1 1))).snd=0 :=
  FirstJetTrace.determinant_tangent (physicalBase o) _
    (physicalTraceM_nonzero o) (E1_nonzero o)

end
end Brent.Paper2.Nonlinear.Receiving.GraphPhysicalFirstJet
