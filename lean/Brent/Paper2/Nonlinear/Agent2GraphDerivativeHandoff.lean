import Brent.Paper2.Nonlinear.Agent137GraphCertificateClosure
import Brent.Paper2.Nonlinear.Agent155DerivativeRepair
import Brent.Paper2.Nonlinear.Agent95MarkedDefect1

/-! Agent 2, independent graph-to-generic route, pinned to 81751ee.
This is an integration candidate, not a claim of a closed actual axis.
The reduced mixed and diagonal tangents and archive binding are
explicit local premises; the graph constants are not premises.
No generic moving-root rank is substituted for weighted graph rank.
-/
namespace Brent.Paper2.Nonlinear.Receiving.Agent2GraphDerivative
open PhysicalSource FirstJetPath Agent26CrossBoundary ActualCrossReduction
open Agent35CrossComplement Agent60CrossRulingJet Agent71SingleAxisJet
open Agent104DerivativeClosure
open CrossPolynomialOperator
open PhysicalReference (rulingRatio)
open scoped BigOperators
noncomputable section

section Diagonal
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The rank row needs only the reduced diagonal tangent. In particular
it need not receive two separately established raw/cubic zeros. -/
theorem diagonalRows_from_reduced_tangent (b : GraphBase K) (l m c d : K)
    (h g : Fin 2)
    (hDiag : ∀ s i j, (CubicReduction.eval
      (movingReduced b (PhysicalReference.rulingRatio b) l m h s i j)
      (diagonalChartJet b l m) (diagonalChartJet b m l)).snd=0)
    (hGraph : ∀ s i j,
      let n := movingReduced b (PhysicalReference.rulingRatio b) l m h s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0)
    (hDegree : ∀ s i j,
      let n := movingReduced b (PhysicalReference.rulingRatio b) l m h s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (s : Fin 2) (i : Fin 16) :
    (∑ j,CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (diagonalIndex s i) j*
        actualDerivativeVector b (PhysicalReference.rulingRatio b) l m h g j)=0 := by
  let p := PhysicalReference.rulingRatio b
  let x := Fin.ofNat 8 (4*g.val+i.val/4)
  let y := Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+i.val%4)
  let n := movingReduced b p l m h s x y
  obtain ⟨hc,hd,hcc,hcd,hdd⟩ := hGraph s x y
  have he := derivative_eval n (diagonalChartJet b l m)
    (diagonalChartJet b m l) hc hd hcc hcd hdd (hDegree s x y)
  have hz : (CubicReduction.eval n (diagonalChartJet b l m)
      (diagonalChartJet b m l)).snd=0 := hDiag s x y
  rw [hz,diagonalChartJet_fst,diagonalChartJet_fst] at he
  simp_rw [actual_diagonal_row]
  unfold actualDerivativeVector
  rw [diagonal_row_action]
  exact he.symm
end Diagonal

section Graph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem actual_constants (g : Fin 2) :
    ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g=0 :=
  Agent137GraphCertificate.actual_graph_vector_zero o 0 g

theorem actual_reduced_constants (s : Fin 2) (i j : Fin 8) :
    CubicReduction.mapCoeff jetFst
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)=
      Agent155DerivativeRepair.zeroCoeff (L o) :=
  Agent155DerivativeRepair.graph_reduced_constant_zero o (actual_constants o) s i j

theorem actual_packed_constants (g : Fin 2) (j : Fin 160) :
    (firstPacked (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) g j).fst=0 :=
  firstPacked_constant_zero (physicalBase o) (rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o) g
    (Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹).Qunit
    (actual_constants o g) j

/-- Only the opposite mixed term remains, on the odd support. -/
def MixedTangent : Prop :=
  ∀ (s : Fin 2) (i j : Fin 8), i.val/4≠j.val/4 →
    (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) 0 s i j).cdd.snd=0

/-- Only the actual reduced evaluation is needed for the 32 diagonal
rows in each parity block. Coordinates include their velocities. -/
def ReducedDiagonalTangent : Prop :=
  ∀ (s : Fin 2) (i j : Fin 8), i.val/4≠j.val/4 →
    (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0

theorem degree_of_mixed_tangent (hm : MixedTangent o) :
    ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0 := by
  apply Agent155DerivativeRepair.graph_degree_from_offblock_mixed o
  intro s i j hij
  dsimp only
  have he := congrArg CubicReduction.Coeff.ccd
    (movingCubic_fst (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o))
  change (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o)).ccd.fst =
      (ActualCubic.chartCoeff (physicalBase o) (graphRoot o) (graphOther o)).ccd at he
  have hq : (movingCubic (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o)).ccd.fst≠0 :=
    he.symm ▸ Agent52GraphPivot.graph_ccd_nonzero o
  apply (Agent143DerivativeDescent.reduceJet_cdd_iff _ _ hq).mp
  change (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
    (graphRoot o) (graphOther o) 0 s i j).cdd=0
  apply TrivSqZeroExt.ext
  · have hz := congrArg CubicReduction.Coeff.cdd (actual_reduced_constants o s i j)
    exact hz
  · exact hm s i j hij

theorem diagonal_tangent_all (hd : ReducedDiagonalTangent o) :
    ∀ s i j, (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0 := by
  intro s i j
  by_cases hij : i.val/4=j.val/4
  · rw [Agent155DerivativeRepair.graph_reduced_same_block o 0 s i j hij]
    simp [CubicReduction.eval,Agent155DerivativeRepair.zeroCoeff]
  · exact hd s i j hij

/-- Keep the actual row identity separate from rank elimination. -/
theorem graph_weighted_rows_of_reduced_tangent
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (hConst : ∀ g : Fin 2,ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) 0 g=0)
    (hDegree : ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j
      n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0)
    (hDiag : ∀ s i j, (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) 0 s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0)
    (hCommonL : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (other g)).map (Polynomial.evalRingHom (graphRoot o))=0)
    (hCommonM : ∀ g : Fin 2, (actualCommonPoly (physicalBase o) 0 g
      (other g)).map (Polynomial.evalRingHom (graphOther o))=0)
    (hArchive : ∀ g : Fin 2,ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g)
    (g : Fin 2) (i : Fin 96) :
    polyCubic (physicalData (physicalBase o) (graphRoot o) (graphOther o)) ∣
      ∑ j : Fin 160, Agent31GraphRankElimination.crossDerivative o 0 g j •
        WeightedCrossRank.weightedRow
          (physicalData (physicalBase o) (graphRoot o) (graphOther o)) g i j := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let p := rulingRatio b
  let a := physicalData b l m
  have hs : l+m= -cg b.physical := by
    rw [← graphCg_binding o]
    exact Agent27RankGraph.graph_sum o
  have hp : l*m= -b.A := by
    rw [← graphA_binding o]
    exact Agent27RankGraph.graph_product o
  have h0 := firstPacked_constant_zero b p l m g op.Qunit (hConst g)
  have hGraph := graph_constant_coefficients b p l m op hConst
  have hv : Agent31GraphRankElimination.crossDerivative o 0 g=
      actualDerivativeVector b p l m 0 g := by
    rw [Agent31GraphRankElimination.crossDerivative]
    change actualDerivativeVector b (Agent31GraphRankJet.p o) l m 0 g=_
    rw [← agent54_graph_ratio o]
  by_cases hi : i.val<48
  · let t : Fin 48 := ⟨i.val,hi⟩
    have ht : (⟨t.val,by have hh := t.isLt; omega⟩ : Fin 96)=i := by
      apply Fin.ext
      rfl
    have h := first_interior_weighted_divisibility op hR hO hs hp hDegree g t
    rw [ht] at h
    rw [hv]
    exact first_weighted_derivative_divisibility b p l m g i
      (graph_cubic_nonzero o) h0 h
  · apply weight_boundary
    by_cases hr : i.val<64
    · let t : Fin 16 := ⟨i.val-48,by omega⟩
      have ht : rulingIndex t=i := by
        apply Fin.ext
        simp [rulingIndex,t] <;> omega
      rw [← ht]
      exact actual_graph_ruling_divisibility o op hR hO 0 g
        (hCommonL g) (hCommonM g) (hArchive g) t
    · let s : Fin 2 := ⟨(i.val-64)/16,by have hh := i.isLt; omega⟩
      let t : Fin 16 := ⟨(i.val-64)%16,Nat.mod_lt _ (by decide)⟩
      have ht : diagonalIndex s t=i := by
        apply Fin.ext
        simp [diagonalIndex,s,t] <;> omega
      rw [← ht]
      apply Agent58GraphConstant.cross_constant_divisibility a g _ (diagonalIndex s t)
        (by simp [diagonalIndex])
      rw [hv]
      exact diagonalRows_from_reduced_tangent b l m 0 0 0 g
        hDiag hGraph hDegree s t

/-- The actual graph constants, chart, receiver and pairing are supplied
by existing theorems. Only the three moving interfaces remain. -/
theorem actual_weighted_rows
    (hm : MixedTangent o) (hd : ReducedDiagonalTangent o)
    (ha : ∀ g : Fin 2, ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g)
    (g : Fin 2) (i : Fin 96) :
    polyCubic (physicalData (physicalBase o) (graphRoot o) (graphOther o)) ∣
      ∑ j : Fin 160, Agent31GraphRankElimination.crossDerivative o 0 g j •
        WeightedCrossRank.weightedRow
          (physicalData (physicalBase o) (graphRoot o) (graphOther o)) g i j :=
  graph_weighted_rows_of_reduced_tangent o
    (Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹)
    (Agent57GraphAxis.physical_graph_receiver o)
    (Agent57GraphAxis.physical_graph_omega o)
    (actual_constants o) (degree_of_mixed_tangent o hm)
    (diagonal_tangent_all o hd)
    (fun g => (Agent137GraphCertificate.actual_graph_common_zeros o 0 g).1)
    (fun g => (Agent137GraphCertificate.actual_graph_common_zeros o 0 g).2)
    ha g i

theorem actual_rank_of_tangents
    (hm : MixedTangent o) (hd : ReducedDiagonalTangent o)
    (ha : ∀ g : Fin 2, ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g)
    (g : Fin 2) : Agent31GraphRankElimination.crossDerivative o 0 g=0 := by
  apply Agent31GraphRankCross.graph_cross_weighted_kernel o g
  rw [Agent31GraphRankPhysical.actual_cross_data]
  exact actual_weighted_rows o hm hd ha g

theorem first_axis_of_tangents
    (hm : MixedTangent o) (hd : ReducedDiagonalTangent o)
    (ha : ∀ g : Fin 2, ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g) : Agent66Completion.SingleAxis :=
  Agent104DerivativeClosure.singleAxis_of_graph_derivative_and_archive o
    (Agent57GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹)
    (Agent57GraphAxis.physical_graph_omega o)
    (fun g => (Agent137GraphCertificate.actual_graph_common_zeros o 0 g).1)
    (fun g => (Agent137GraphCertificate.actual_graph_common_zeros o 0 g).2)
    ha (actual_rank_of_tangents o hm hd ha)

theorem marked_cross_of_single_axis (ha : Agent66Completion.SingleAxis) :
    Commute Agent33MarkedDescentFinal.Z Agent72MarkedOdd.B :=
  Agent95MarkedDefect1.cross_commutes_ZB
    (Agent46FinalTheorem.one_cross (Agent66Completion.one_axes_of_single ha))

theorem marked_cross_of_tangents
    (hm : MixedTangent o) (hd : ReducedDiagonalTangent o)
    (ha : ∀ g : Fin 2, ArchiveAxisBinding (physicalBase o)
      (graphRoot o) (graphOther o) 0 g) :
    Commute Agent33MarkedDescentFinal.Z Agent72MarkedOdd.B :=
  marked_cross_of_single_axis (first_axis_of_tangents o hm hd ha)

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.Agent2GraphDerivative
