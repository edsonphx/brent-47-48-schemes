import Brent.Paper2.Nonlinear.GraphPhysicalJetCommutation
import Brent.Paper2.Nonlinear.GraphEvenPencilBalance
import Brent.Paper2.Nonlinear.GraphConstantCross
import Brent.Paper2.Nonlinear.UnitReferenceCommutation

/-! The actual reduced cross numerators vanish on the full moving
graph diagonal, for both odd slices and both ordered references.
The proof transports the physical normalized first jet through the
two actual invertible diagonal pencils. The trace-selector cubic
is supplied by exact determinant balance, with all root velocities
and original physical coefficients retained. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphDiagonalCross
open PhysicalSource FirstJetPath CrossBoundary GraphClosure DiagonalClosure
open CrossPolynomialOperator
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio refR refU)
open GraphNormalizedVertexJets (referenceInverseJet)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance : DecidableEq RankSource.K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "t" => rulingRatio (physicalBase o)
local notation "c" => diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o)
local notation "d" => diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o)
local notation "RI" => referenceInverseJet o

def leftPencil : Jet8 (L o) := H (JetSpectral.movingData b t l m).left c
def rightPencil : Jet8 (L o) := H (JetSpectral.movingData b t l m).right d
def oddNumerator (h : Fin 2) : Jet8 (L o) :=
  ringAffine (movingOddAffine b t l m h) c d

private theorem matrix_jet_unit (M : Jet8 (L o))
    (h : IsUnit (M.map jetFst)) : IsUnit M := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  change IsUnit (jetFst M.det)
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

theorem left_pencil_fst :
    (leftPencil o).map jetFst = GraphZeros.pencil b l := by
  change (H (JetSpectral.movingRef b l (rootDot t l m)) c).map jetFst = _
  rw [map_H, JetSpectral.movingRef_fst]
  change refR b l + c.fst • refU b l = _
  rw [diagonalChartJet_fst]
  have he := GraphZeros.diagonal_chart_even (GraphAxis.physical_graph_chart o 0 b.A⁻¹)
  simpa only [GraphZeros.coord, div_eq_mul_inv, mul_comm] using he

theorem right_pencil_fst :
    (rightPencil o).map jetFst = GraphZeros.pencil b m := by
  change (H (JetSpectral.movingRef b m (rootDot t m l)) d).map jetFst = _
  rw [map_H, JetSpectral.movingRef_fst]
  change refR b m + d.fst • refU b m = _
  rw [diagonalChartJet_fst]
  have he := GraphZeros.diagonal_chart_even
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹).swapped
  simpa only [GraphZeros.coord, div_eq_mul_inv, mul_comm] using he

/-- Both selected moving pencils are units because their original
constant physical determinants are certified nonzero. -/
theorem pencil_units : IsUnit (leftPencil o) ∧ IsUnit (rightPencil o) := by
  have hu := GraphConstant.graph_pencils_nonzero o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹)
  constructor
  · apply matrix_jet_unit o
    rw [left_pencil_fst]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu.1)
  · apply matrix_jet_unit o
    rw [right_pencil_fst]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu.2)

theorem left_pencil_physical :
    leftPencil o = evenZero b + rootJet t l m • evenOne b := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact diagonal_even_pencil b op.graph.physical l m op.distinct
    (GraphAxis.physical_graph_sum o) (GraphAxis.physical_graph_prod o)
    (CubicBalance.donorRefUnit b op.graph.physical op.donor)
    op.Qunit op.p0 op.gramL

theorem right_pencil_physical :
    rightPencil o = evenZero b + rootJet t m l • evenOne b := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  exact diagonal_even_pencil b op.graph.physical m l op.distinct.symm
    (by simpa [add_comm] using GraphAxis.physical_graph_sum o)
    (by simpa [mul_comm] using GraphAxis.physical_graph_prod o)
    (CubicBalance.donorRefUnit b op.graph.physical op.donor)
    op.Qunit op.p0 op.gramR

theorem odd_numerator_physical (h : Fin 2) :
    oddNumerator o h = epsQO b (slope b t) • physicalOddReceivingJet b h :=
  diagonal_odd_numerator_physical b (GraphAxis.physical_graph_open o) l m
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹).distinct
    (GraphAxis.physical_graph_prod o) h

theorem normalized_even_pair :
    Commute (leftPencil o * RI) (rightPencil o * RI) := by
  rw [left_pencil_physical, right_pencil_physical]
  exact GraphPhysicalJetCommutation.pencil_even_even o _ _

theorem normalized_left_odd (h : Fin 2) :
    Commute (leftPencil o * RI) (oddNumerator o h * RI) := by
  rw [left_pencil_physical, odd_numerator_physical]
  exact GraphPhysicalJetCommutation.pencil_even_odd o _ _ h

theorem normalized_right_odd (h : Fin 2) :
    Commute (rightPencil o * RI) (oddNumerator o h * RI) := by
  rw [right_pencil_physical, odd_numerator_physical]
  exact GraphPhysicalJetCommutation.pencil_even_odd o _ _ h

/-- Actual left-reference cross identity at the full diagonal jet. -/
theorem actual_left_triple (h : Fin 2) :
    rightPencil o * J (JetSpectral.movingData b t l m).left c * oddNumerator o h =
      oddNumerator o h * J (JetSpectral.movingData b t l m).left c * rightPencil o := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hj := JetSpectral.moving_inverse_pair b op.graph.physical l (rootDot t l m) c
    (CubicBalance.donorRefUnit b op.graph.physical op.donor)
    (ActualRulingRatio.cgDen_ne b op.graph) op.r op.refL op.gramL
  exact UnitReferenceCommutation.rebase_weighted_triple
    (rightPencil o) (leftPencil o) (oddNumerator o h) (vertexEven b 1) RI
    (J (JetSpectral.movingData b t l m).left c)
    (q (JetSpectral.movingData b t l m).left c)
    (GraphNormalizedVertexJets.moving_reference_inverse_pair o).2
    (pencil_units o).1 hj.1 (normalized_even_pair o).symm
    (normalized_right_odd o h) (normalized_left_odd o h)

/-- Actual right-reference cross identity at the full diagonal jet. -/
theorem actual_right_triple (h : Fin 2) :
    leftPencil o * J (JetSpectral.movingData b t l m).right d * oddNumerator o h =
      oddNumerator o h * J (JetSpectral.movingData b t l m).right d * leftPencil o := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hj := JetSpectral.moving_inverse_pair b op.graph.physical m (rootDot t m l) d
    (CubicBalance.donorRefUnit b op.graph.physical op.donor)
    (ActualRulingRatio.cgDen_ne b op.graph) op.r op.refR op.gramR
  exact UnitReferenceCommutation.rebase_weighted_triple
    (leftPencil o) (rightPencil o) (oddNumerator o h) (vertexEven b 1) RI
    (J (JetSpectral.movingData b t l m).right d)
    (q (JetSpectral.movingData b t l m).right d)
    (GraphNormalizedVertexJets.moving_reference_inverse_pair o).2
    (pencil_units o).2 hj.1 (normalized_even_pair o)
    (normalized_left_odd o h) (normalized_right_odd o h)

theorem actual_reduced_diagonal_matrix_zero (h s : Fin 2) :
    JetSpectral.reducedMatrix b t l m h s c d = 0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hz := GraphEvenPencilBalance.actual_diagonal_cubic_zero o
  fin_cases s
  · rw [JetSpectral.reduced_left_binding b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      t l m op.refL h c d hz]
    exact sub_eq_zero.mpr (actual_left_triple o h)
  · rw [JetSpectral.reduced_right_binding b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      t l m op.refR h c d hz]
    exact sub_eq_zero.mpr (actual_right_triple o h)

/-- Unconditional reduced diagonal tangent, together with its
constant value, for every actual odd slice and every matrix entry. -/
theorem actual_reduced_diagonal_zero (h s : Fin 2) (i j : Fin 8) :
    CubicReduction.eval (movingReduced b t l m h s i j) c d = 0 := by
  exact congrFun (congrFun (actual_reduced_diagonal_matrix_zero o h s) i) j

end
end Brent.Paper2.Nonlinear.Receiving.GraphDiagonalCross
