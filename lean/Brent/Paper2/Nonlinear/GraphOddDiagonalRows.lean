import Brent.Paper2.Nonlinear.GraphReducedOddDiagonal
import Brent.Paper2.Nonlinear.GraphOddSliceDegree
import Brent.Paper2.Nonlinear.GraphConstantBinding
import Brent.Paper2.Nonlinear.BoundaryJetRows

/-! The complete reduced odd diagonal identity supplies all 64
archived diagonal evaluation rows.  Their tangent is taken only
after explicitly accounting for the derivative of the evaluation
coordinates and the constant coefficient vector. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOddDiagonalRows
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary
open OddInterior OddJetCoefficients
open OddClosure (evalIndex evalIndex_decode eval_contraction selectedMon)
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open PhysicalReference (rulingRatio)
open CrossComplement (graph_ratio)
open GraphRankOdd (graphOddData)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "c" => diagonalChartJet b l m
local notation "d" => diagonalChartJet b m l

/-- The two pure cubic support identities hold as full dual numbers. -/
theorem actual_cubic_support :
    (cubicJet b p l m).ccc=0 ∧ (cubicJet b p l m).ddd=0 := by
  rw [MovingOddCubicBinding.cubic_jet_binding,← graph_ratio o]
  exact DerivativeDescent.graph_moving_cubic_pure_zero o
    (GraphAxis.physical_graph_chart o 0 b.A⁻¹)

theorem packed_column (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    graphPacked b p l m (OddInterior.column g ch k e)=
      CubicReduction.vector (actualReduced b p l m ch
        (physIndex g (Fin.ofNat 4 (e.val/4)))
        (physIndex g (Fin.ofNat 4 e.val))) ch.val k := by
  simp only [graphPacked,pack,grade_column,chart_column,mon_column,entry_column,
    CrossProjectorBinding.vec,CrossPolynomialOperator.block,graphCoefficients,
    graph_physIndex]

/-- Every actual seven-coefficient row evaluates to zero on the
complete physical diagonal jet, including the moving inverse. -/
theorem actual_diagonal_entry (g ch : Fin 2) (e : Fin 16) :
    (∑ k : Fin 7,graphPacked b p l m (OddInterior.column g ch k e)*
      OddJetCoefficient.mon c d ch.val k)=0 := by
  let i := physIndex g (Fin.ofNat 4 (e.val/4))
  let j := physIndex g (Fin.ofNat 4 e.val)
  have hz : CubicReduction.eval (actualReduced b p l m ch i j) c d=0 := by
    rw [← graph_ratio o]
    exact GraphDiagonalOdd.actual_reduced_odd_diagonal_zero o ch i j
  obtain ⟨hp0,hd0,hp1,hc1⟩ := graph_actual_reduced_support b p l m
    (OddDerivative.graph_cubic_jet_pivot o)
    (actual_cubic_support o).1 (actual_cubic_support o).2 i j
  simp_rw [packed_column]
  fin_cases ch
  · exact (CubicReduction.left_basis _ c d hp0 hd0).symm.trans hz
  · exact (CubicReduction.right_basis _ c d hp1 hc1).symm.trans hz

/-- All 64 actual diagonal equations, in the original 448-column
ordering, with no additional physical identity as a premise. -/
theorem actual_diagonal_jet_rows (i : Fin 64) :
    (∑ j : Fin 448,graphPacked b p l m j*
      OddJetCoefficient.evalRow c d i j false)=0 := by
  rw [← evalIndex_decode i,eval_contraction]
  simpa only [selectedMon,Bool.false_and,if_false] using
    actual_diagonal_entry o (Fin.ofNat 2 (i.val/32))
      (Fin.ofNat 2 (i.val/16)) (Fin.ofNat 16 i.val)

/-- Both actual coordinate values are those archived in the graph
operator; no replacement by a finite-field point is made. -/
theorem actual_diagonal_values :
    c.fst=(graphOddData o).diagonalC ∧ d.fst=(graphOddData o).diagonalD := by
  change c.fst=(GraphRankCross.graphData o).diagonalC ∧
    d.fst=(GraphRankCross.graphData o).diagonalD
  rw [GraphRankPhysical.actual_cross_data]
  simp [diagonalChartJet_fst,CrossPolynomialOperator.physicalData,
    div_eq_mul_inv,mul_comm]

/-- The coordinate derivative term is removed using the separately
proved zero constant vector, rather than being omitted. -/
theorem derivative_diagonal_eval
    (hconstant : ∀ j,(graphPacked b p l m j).fst=0) (i : Fin 64) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      OddJetCoefficient.evalRow (graphOddData o).diagonalC
        (graphOddData o).diagonalD i j false)=0 := by
  have hz := congrArg (BoundaryJet.tangentHom (A:=L o))
    (actual_diagonal_jet_rows o i)
  rw [map_sum,map_zero] at hz
  have he (j : Fin 448) :
      BoundaryJet.tangentHom (graphPacked b p l m j*
        OddJetCoefficient.evalRow c d i j false)=
      GraphRankElimination.oddDerivative o j*
        OddJetCoefficient.evalRow (graphOddData o).diagonalC
          (graphOddData o).diagonalD i j false := by
    have hr := OddJetCoefficient.map_evalRow jetFst c d i j false
    change (OddJetCoefficient.evalRow c d i j false).fst=
      OddJetCoefficient.evalRow c.fst d.fst i j false at hr
    have hj := congrFun (graphPacked_snd b p l m) j
    change (graphPacked b p l m j).snd=GraphRankElimination.oddDerivative o j at hj
    change (graphPacked b p l m j*OddJetCoefficient.evalRow c d i j false).snd=_
    simp only [DualNumber.snd_mul,smul_eq_mul,hconstant j,zero_mul,zero_add,hr,hj,
      (actual_diagonal_values o).1,(actual_diagonal_values o).2]
    exact mul_comm _ _
  simpa only [he] using hz

theorem derivative_diagonal_rows
    (hconstant : ∀ j,(graphPacked b p l m j).fst=0)
    (i : Fin 328) (hi : 264≤i.val) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      GraphRankOddOperator.row (graphOddData o) 0 0 i j)=0 := by
  have h0 : ¬i.val<104 := by omega
  have h1 : ¬i.val<168 := by omega
  have h2 : ¬i.val<232 := by omega
  have h3 : ¬i.val<264 := by omega
  simp only [GraphRankOddOperator.row,if_neg h0,if_neg h1,if_neg h2,if_neg h3]
  exact derivative_diagonal_eval o hconstant (Fin.ofNat 64 (i.val-264))

end
end Brent.Paper2.Nonlinear.Receiving.GraphOddDiagonalRows
