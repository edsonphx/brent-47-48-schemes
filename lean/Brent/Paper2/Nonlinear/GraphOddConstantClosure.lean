import Brent.Paper2.Nonlinear.GraphOddBoundaryClosure
import Brent.Paper2.Nonlinear.CubicObstructionFinal
import Brent.Paper2.Nonlinear.OddDivisibilityOperator

/-! The actual constant odd vector vanishes by the complete graph
rank certificate.  Interior, finite boundary, infinity, cubic ruling,
and diagonal equations are supplied by independent physical identities;
no odd coefficient or odd tangent is assumed to vanish. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddConstantClosure
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary ActualCrossReduction
open ActualOddRulingDegree ActualAffineInverse ActualDonorCancellation
open CubicBalance
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (refR rulingRatio)
open CrossComplement (graph_ratio)
open GraphRankOdd (graphOddData)
open GraphRankOddOperator (row)
open GraphConstant (oddConstant)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
local notation "b" => physicalBase o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "v" => diagonalInput b

/-- The exact cubic ruling obstruction already vanishes on the
actual characteristic-zero graph component. -/
theorem actual_constant_cubic_eval (r : Fin 32) :
    (∑ j : Fin 448,oddConstant o j*
      OddRankPolynomial.rulingRow (graphOddData o).source false r j)=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  have href : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero (GraphAxis.physical_graph_receiver o)
      (GraphAxis.physical_graph_omega o)
  have hs := CubicRulingClosureIdentities.source_cubic_of_obstruction op
    href (OddGraphPhysicalUnits.graph_eta_den_nonzero o)
    (CubicObstruction.actual_graph_obstruction_zero o)
  apply Brent.Paper2.Nonlinear.OddDivisibility.ruling_rows_zero
  intro g
  have hb := cubic_ruling_block b op.graph.physical v (rulingRatio b) l m
    (GraphAxis.physical_graph_omega o) hs g
  change OddRankPolynomial.rulingM (graphOddData o).source false false g*
      OddInterior.unpackBlock (FinalRemainder.packed b v l m) g 0 5=
    OddRankPolynomial.rulingM (graphOddData o).source true false g*
      OddInterior.unpackBlock (FinalRemainder.packed b v l m) g 1 5
  rw [OddDivisibility.packed_block,OddDivisibility.packed_block,
    OddDivisibility.coefficient_cubic_left op,OddDivisibility.coefficient_cubic_right op]
  simpa only [OddRankPolynomial.rulingM,if_false,if_true,graphOddData,
    GraphRankPhysical.actual_cross_data,CrossPolynomialOperator.physicalData,
    CrossPolynomialOperator.physicalRef,GraphRankPhysical.sourceOm_binding,
    ← graph_ratio o,OddDivisibility.blocks_agree,SmallDet.det4_eq,
    ← Lfull,rulingD,Matrix.smul_mul] using hb

theorem actual_constant_cubic_rows (i : Fin 328)
    (hi : 232≤i.val) (hj : i.val<264) :
    (∑ j : Fin 448,oddConstant o j*row (graphOddData o) 0 0 i j)=0 := by
  have h0 : ¬i.val<104 := by omega
  have h1 : ¬i.val<168 := by omega
  have h2 : ¬i.val<232 := by omega
  simp only [row,if_neg h0,if_neg h1,if_neg h2,if_pos hj]
  exact actual_constant_cubic_eval o (Fin.ofNat 32 (i.val-232))

/-- The whole constant odd vector is eliminated with no remaining
interior, boundary, cubic, infinity, or diagonal premise. -/
theorem actual_constant_zero : oddConstant o=0 := by
  let op := GraphAxis.physical_graph_chart o 0 b.A⁻¹
  obtain ⟨hx,hy⟩ := GraphConstant.graph_pencils_nonzero o op
  have hL : ∀ h : Fin 2,leftMatrix b v l m h=0 := by
    intro h
    funext k
    exact GraphCertificate.actual_graph_left_zero o h k
  have hM : ∀ h : Fin 2,rightMatrix b v l m h=0 := by
    intro h
    funext k
    exact GraphCertificate.actual_graph_right_zero o h k
  apply GraphConstant.oddConstant_zero o op hx hy
    (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o)
  · exact GraphConstant.oddConstant_interior o op
      (GraphAxis.physical_graph_receiver o) (GraphAxis.physical_graph_omega o) hL hM
  · exact GraphOddBoundaryClosure.actual_constant_boundary_rows o
  · exact actual_constant_cubic_rows o

/-- The actual archive coefficient vector has zero constant part;
this is the justified cancellation used by all derivative rows. -/
theorem actual_packed_constant_zero (j : Fin 448) :
    (OddInterior.graphPacked b (GraphRankJet.p o) l m j).fst=0 := by
  have h := congrFun (GraphConstant.odd_jet_constant_binding o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹)) j
  rw [actual_constant_zero] at h
  exact h

theorem actual_finite_boundary_derivative_rows (i : Fin 64) :
    AdjoinRoot.mk (GraphRankElimination.boundaryQuadratic o)
      (GraphRankElimination.boundaryNumerator o
        (GraphRankElimination.oddDerivative o) i)=0 :=
  GraphOddBoundaryClosure.derivative_boundary_rows o (actual_packed_constant_zero o) i

theorem actual_diagonal_derivative_rows (i : Fin 328) (hi : 264≤i.val) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      row (graphOddData o) 0 0 i j)=0 :=
  GraphOddDiagonalRows.derivative_diagonal_rows o (actual_packed_constant_zero o) i hi

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddConstantClosure
