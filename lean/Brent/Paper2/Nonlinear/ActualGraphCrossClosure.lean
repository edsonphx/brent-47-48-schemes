import Brent.Paper2.Nonlinear.ActualGraphDerivativeClosure
import Brent.Paper2.Nonlinear.CrossJetWeightedRows
import Brent.Paper2.Nonlinear.DerivativeClosureRank
import Brent.Paper2.Nonlinear.MarkedEvenCentralizer

/-! Close both actual cross families by graph differentiation and exact
fixed-field descent. Every physical moving identity is supplied for both
odd slices; the weighted rank certificate is used only for injectivity. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualGraphCrossClosure
open PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open ActualDonorCancellation CubicBalance
open CrossComplement CrossRulingJet CrossRigidity
open DerivativeClosure CrossJetWeightedRows
open CrossPolynomialOperator
open PhysicalReference (rulingRatio)
open RankGraph GraphRankLocal
open GraphRankPhysical (physicalBase graphA_binding graphCg_binding)
open scoped BigOperators
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

theorem actual_constant_coefficients (h : Fin 2) :
    ∀ s i j,
      let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j
      n.c.fst=0 ∧ n.d.fst=0 ∧ n.cc.fst=0 ∧ n.cd.fst=0 ∧ n.dd.fst=0 :=
  DerivativeClosure.graph_slice_constant_coefficients
    (physicalBase o) (rulingRatio (physicalBase o)) (graphRoot o) (graphOther o) h
    (GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹)
    (GraphCertificate.actual_graph_vector_zero o h)

/-- Both moving cross numerators have the original five-monomial
degree after the common-pivot reduction. -/
theorem actual_reduced_degree (h s : Fin 2) (i j : Fin 8) :
    let n := movingReduced (physicalBase o) (rulingRatio (physicalBase o))
      (graphRoot o) (graphOther o) h s i j
    n.ccc=0 ∧ n.ccd=0 ∧ n.cdd=0 ∧ n.ddd=0 :=
  DerivativeDescent.moving_reduced_degree_of_cubic_and_mixed _ _ _ _ h s i j
    (GraphPivot.graph_ccd_nonzero o)
    (DerivativeDescent.graph_moving_cubic_pure_zero o
      (GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹))
    (MovingReferenceTransport.actual_mixed_relation o h s i j)

theorem actual_diagonal_tangent (h s : Fin 2) (i j : Fin 8) :
    (CubicReduction.eval
      (movingReduced (physicalBase o) (rulingRatio (physicalBase o))
        (graphRoot o) (graphOther o) h s i j)
      (diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o))
      (diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o))).snd=0 := by
  rw [movingReduced,reduceJet_on_cubic _ _ _ _
      (GraphEvenPencilBalance.actual_diagonal_cubic_zero o),
    MovingDiagonalCross.actual_raw_diagonal_zero]
  rfl

/-- All 96 weighted row identities hold for either physical odd slice.
The interior identities are differentiated in the moving cubic quotient;
the ruling and diagonal rows use the actual archive and physical path. -/
theorem actual_weighted_rows (h g : Fin 2) (i : Fin 96) :
    polyCubic (physicalData (physicalBase o) (graphRoot o) (graphOther o)) ∣
      ∑ j : Fin 160, GraphRankElimination.crossDerivative o h g j •
        WeightedCrossRank.weightedRow
          (physicalData (physicalBase o) (graphRoot o) (graphOther o)) g i j :=
  DerivativeClosure.graph_oddSlice_weighted_rows o h
    (GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹)
    (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
    (GraphCertificate.actual_graph_vector_zero o h) (actual_reduced_degree o h)
    (actual_diagonal_tangent o h)
    (fun g => (GraphCertificate.actual_graph_common_zeros o h g).1)
    (fun g => (GraphCertificate.actual_graph_common_zeros o h g).2)
    (MovingArchiveAxisTransport.actual_archive_axis_binding o h) g i

theorem actual_rank_zero (h g : Fin 2) :
    GraphRankElimination.crossDerivative o h g=0 := by
  apply GraphRankCross.graph_cross_weighted_kernel o g
  rw [GraphRankPhysical.actual_cross_data]
  exact actual_weighted_rows o h g

include o

/-- Both original cross families vanish in the marked generic field.
The descent uses a characteristic-zero common quadratic and its actual
moving derivative, rather than a vanishing residue calculation. -/
theorem actual_cross_zeros : MarkedDescentChart.CrossZeros := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let p := rulingRatio b
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hO := GraphAxis.physical_graph_omega o
  let f : Fin 2 → Fin 2 → DualNumber (L o) :=
    fun _ g => movingDen p l m*movingShiftDet b p l m g
  have hs : l+m= -cg b.physical := by
    rw [← graphCg_binding o]
    exact RankGraph.graph_sum o
  have hp : l*m= -b.A := by
    rw [← graphA_binding o]
    exact RankGraph.graph_product o
  have hD : 1+p*l≠0 := by
    change 1+rulingRatio (physicalBase o)*graphRoot o≠0
    rw [graph_ratio o]
    exact GraphRankJet.left_den_ne o
  have hd := donorRefUnit b op.graph.physical op.donor
  have hf (h g : Fin 2) : (f h g).fst≠0 := by
    have hdet : (movingDet b p l m g).fst≠0 := by
      rw [movingDet_fst,SmallDet.det4_eq]
      exact ActualMixedCubic.block_det_ne _
        (reference_even b l) op.refL g
    have hshift : (movingShiftDet b p l m g).fst≠0 := by
      intro hz
      rw [reference_det_jet b op.graph.physical hd hO p l m g] at hdet
      simp [TrivSqZeroExt.fst_mul,hz] at hdet
    change (movingDen p l m*movingShiftDet b p l m g).fst≠0
    rw [TrivSqZeroExt.fst_mul,movingDen_fst]
    exact mul_ne_zero hD hshift
  apply crossZeros_of_graph_rank_and_binding o
    (fun h g => (GraphCertificate.actual_graph_common_zeros o h g).1)
    (fun h g => (GraphCertificate.actual_graph_common_zeros o h g).2)
    (actual_rank_zero o) f hf
  intro h g
  have hea : (actualAxisData b h g (CrossPolynomialOperator.other g)).ea+
      p*(actualAxisData b h g (CrossPolynomialOperator.other g)).ec=0 :=
    actual_boundary_ratio b op.graph op.donor op.ruling op.p0
  change physicalCommonJet b h g l m=
    f h g • (dj (block (Om b.physical) g) 0 *
      axisJetBlock b (GraphRankJet.p o) l m h g *
      dj (block (fixedGauge b) (CrossPolynomialOperator.other g)) 0)
  rw [physical_common_mobius b h g l m op.distinct hs hp hea]
  change movingDen p l m • archiveJet b h g l m=_
  rw [(MovingArchiveAxisTransport.actual_archive_axis_binding o h g).1,smul_smul]
  rw [← graph_ratio o] <;> rfl

/-- The second original odd slice commutes with the square of the
actual cyclic generator, without an odd-commutator premise. -/
theorem actual_square_second :
    Commute (Residual.ActualReceiverCyclic.gen^2) (MarkedCyclicClosure.slice 3) :=
  MarkedEvenCentralizer.square_second_of_cross (actual_cross_zeros o)

end
end Brent.Paper2.Nonlinear.Receiving.ActualGraphCrossClosure
