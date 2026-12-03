import Brent.Paper2.Nonlinear.GraphDiagonalCross
import Brent.Paper2.Nonlinear.MovingReceiverBaseline
import Brent.Paper2.Nonlinear.MovingOddCubicBinding

/-! Exact odd commutator vanishing at the full moving physical
graph diagonal. The argument uses the four original physical odd
scalar certificates and retains the moving normalizing reference,
the two ordered root velocities and the physical numerator scale. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphDiagonalOdd
open PhysicalSource FirstJetPath CrossBoundary GraphClosure DiagonalClosure
open CrossPolynomialOperator
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open GraphNormalizedVertexJets (referenceInverseJet)
open GraphDiagonalCross
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "t" => rulingRatio (physicalBase o)
local notation "c" => diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o)
local notation "d" => diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o)
local notation "RI" => referenceInverseJet o

theorem normalized_odd_pair (h k : Fin 2) :
    Commute (oddNumerator o h * RI) (oddNumerator o k * RI) := by
  rw [odd_numerator_physical, odd_numerator_physical]
  exact GraphPhysicalJetCommutation.scaled_odd_pair o _ _ h k

theorem actual_left_odd_triple :
    oddNumerator o 0 * J (JetSpectral.movingData b t l m).left c * oddNumerator o 1 =
      oddNumerator o 1 * J (JetSpectral.movingData b t l m).left c * oddNumerator o 0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hj := JetSpectral.moving_inverse_pair b op.graph.physical l (rootDot t l m) c
    (CubicBalance.donorRefUnit b op.graph.physical op.donor)
    (ActualRulingRatio.cgDen_ne b op.graph) op.r op.refL op.gramL
  exact UnitReferenceCommutation.rebase_weighted_triple
    (oddNumerator o 0) (leftPencil o) (oddNumerator o 1) (vertexEven b 1) RI
    (J (JetSpectral.movingData b t l m).left c)
    (q (JetSpectral.movingData b t l m).left c)
    (GraphNormalizedVertexJets.moving_reference_inverse_pair o).2
    (pencil_units o).1 hj.1 (normalized_left_odd o 0).symm
    (normalized_odd_pair o 0 1) (normalized_left_odd o 1)

theorem actual_right_odd_triple :
    oddNumerator o 0 * J (JetSpectral.movingData b t l m).right d * oddNumerator o 1 =
      oddNumerator o 1 * J (JetSpectral.movingData b t l m).right d * oddNumerator o 0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have hj := JetSpectral.moving_inverse_pair b op.graph.physical m (rootDot t m l) d
    (CubicBalance.donorRefUnit b op.graph.physical op.donor)
    (ActualRulingRatio.cgDen_ne b op.graph) op.r op.refR op.gramR
  exact UnitReferenceCommutation.rebase_weighted_triple
    (oddNumerator o 0) (rightPencil o) (oddNumerator o 1) (vertexEven b 1) RI
    (J (JetSpectral.movingData b t l m).right d)
    (q (JetSpectral.movingData b t l m).right d)
    (GraphNormalizedVertexJets.moving_reference_inverse_pair o).2
    (pencil_units o).2 hj.1 (normalized_right_odd o 0).symm
    (normalized_odd_pair o 0 1) (normalized_right_odd o 1)

/-- The complete physical odd diagonal identity, in either ordered
reference channel, includes both constant and tangent values. -/
theorem actual_odd_diagonal_zero (ch : Fin 2) :
    CommutatorIdentities.odd (oddNumerator o 0) (oddNumerator o 1)
      (if ch=0 then J (JetSpectral.movingData b t l m).left c
       else J (JetSpectral.movingData b t l m).right d) = 0 := by
  fin_cases ch
  · exact sub_eq_zero.mpr (actual_left_odd_triple o)
  · exact sub_eq_zero.mpr (actual_right_odd_triple o)

/-- The constant affine odd term is zero as a full moving jet,
including the derivative of the original reference inverse. -/
theorem actual_baseline_odd_zero (ch : Fin 2) :
    CommutatorIdentities.odd (dj (R b.physical 2) 0) (dj (R b.physical 3) 0)
      (if ch=0 then movingJ0 b l (rootDot t l m)
       else movingJ0 b m (rootDot t m l)) = 0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  fin_cases ch
  · exact MovingReceiverBaseline.moving_odd_zero b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      l (rootDot t l m) op.refL 2 3
  · exact MovingReceiverBaseline.moving_odd_zero b op.graph.physical op.donor
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
      m (rootDot t m l) op.refR 2 3

theorem actual_odd_cubic_zero :
    CubicReduction.eval (OddJetCoefficients.cubicJet b t l m) c d = 0 := by
  rw [MovingOddCubicBinding.cubic_jet_binding]
  exact GraphEvenPencilBalance.actual_diagonal_cubic_zero o

end
end Brent.Paper2.Nonlinear.Receiving.GraphDiagonalOdd
