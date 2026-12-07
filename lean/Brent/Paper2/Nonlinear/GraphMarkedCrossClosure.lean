import Brent.Paper2.Nonlinear.GraphOddSliceDegree
import Brent.Paper2.Nonlinear.GraphDiagonalCross
import Brent.Paper2.Nonlinear.MovingArchiveAxisTransport
import Brent.Paper2.Nonlinear.GraphCertificateClosure
import Brent.Paper2.Nonlinear.CentralizerClosure

/-! Both original marked cross commutators follow from the exact
moving graph equations, the weighted graph rank certificate, and
fixed-field descent. The square condition is a consequence of these
two cross identities and the original even centralizer basis. -/
namespace Brent.Paper2.Nonlinear.GraphMarkedCrossClosure
open Residual Receiving PhysicalSource
open FirstJetPath CrossBoundary ActualCrossReduction
open CrossComplement CrossRulingJet
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open MarkedDescentChart (Hm Jl N)
open MarkedDescentFinal (Z)
open MarkedOdd (B C)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _

/-- The actual derivative vector vanishes for either original odd
slice, with no remaining tangent or archive-binding premise. -/
theorem actual_graph_derivative (o h g : Fin 2) :
    GraphRankElimination.crossDerivative o h g=0 := by
  let op := GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹
  apply DerivativeClosure.graph_oddSlice_derivative_zero o h op
    (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
    (GraphCertificate.actual_graph_vector_zero o h)
    (GraphOddSlice.actual_reduced_degree o h)
    ?_ (fun k => (GraphCertificate.actual_graph_common_zeros o h k).1)
    (fun k => (GraphCertificate.actual_graph_common_zeros o h k).2)
    (MovingArchiveAxisTransport.actual_archive_axis_binding o h) g
  intro s i j
  rw [GraphDiagonalCross.actual_reduced_diagonal_zero o h s i j]
  rfl

/-- Each selected odd-slice pure axis descends to the original
characteristic-zero ordered-root source. -/
theorem actual_odd_axis (o h : Fin 2) :
    WeightedCyclicCompletion.OddAxis h :=
  DerivativeClosure.oddAxis_of_graph_derivative_and_archive o h
    (GraphAxis.physical_graph_chart o 0 (physicalBase o).A⁻¹)
    (GraphAxis.physical_graph_omega o)
    (fun g => (GraphCertificate.actual_graph_common_zeros o h g).1)
    (fun g => (GraphCertificate.actual_graph_common_zeros o h g).2)
    (MovingArchiveAxisTransport.actual_archive_axis_binding o h)
    (actual_graph_derivative o h)

theorem actual_single_axis : WeightedCyclicCompletion.SingleAxis :=
  actual_odd_axis 0 0

/-- Both marked left cross equations use the unchanged receiving
reference, source coefficients and selected formal receiving root. -/
theorem actual_marked_cross (h : Fin 2) :
    CommutatorIdentities.cross Hm Jl (N h)=0 :=
  WeightedCyclicCompletion.marked_cross_of_odd_axis h (actual_odd_axis 0 h)

theorem actual_first_marked_commutation : Commute Z B :=
  MarkedEvenCentralizer.Z_commute_odd_of_cross 0 (actual_marked_cross 0)

theorem actual_second_marked_commutation : Commute Z C :=
  MarkedEvenCentralizer.Z_commute_odd_of_cross 1 (actual_marked_cross 1)

/-- The independent square-commutation hypothesis is eliminated. -/
theorem actual_square_commutation :
    Commute (ActualReceiverCyclic.gen^2) (MarkedCyclicClosure.slice 3) :=
  CentralizerClosure.square_commutes_C
    actual_first_marked_commutation actual_second_marked_commutation

end
end Brent.Paper2.Nonlinear.GraphMarkedCrossClosure
