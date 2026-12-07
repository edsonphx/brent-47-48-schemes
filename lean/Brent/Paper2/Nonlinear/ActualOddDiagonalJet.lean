import Brent.Paper2.Nonlinear.ActualMovingOddBoundary
import Brent.Paper2.Nonlinear.OddBoundaryInfinity
import Brent.Paper2.Nonlinear.OddGraphJetRows

/-! The last 64 graph odd rows are the original diagonal evaluations.
The full reduced remainder is zero along the physical moving path.
Only after constant-vector elimination do we extract its tangent. -/
namespace Brent.Paper2.Nonlinear.Receiving.ActualOddDiagonalJet
open scoped BigOperators
open PhysicalSource FirstJetPath CrossBoundary
open OddInterior OddJetCoefficients
open RankGraph GraphRankLocal (L)
open GraphRankPhysical (physicalBase)
open GraphRankOdd (graphOddData)
open GraphRankOddOperator (row)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
local notation "b" => physicalBase o
local notation "p" => GraphRankJet.p o
local notation "l" => graphRoot o
local notation "m" => graphOther o
local notation "c" => diagonalChartJet (physicalBase o) (graphRoot o) (graphOther o)
local notation "d" => diagonalChartJet (physicalBase o) (graphOther o) (graphRoot o)

theorem actual_diagonal_matrix (ch : Fin 2) :
    (∑ k : Fin 7,OddBoundary.weight c d ch k false •
      graphCoefficients b p l m ch k)=0 := by
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
  change (∑ k : Fin 7,OddJetCoefficient.mon c d ch.val k*
    CubicReduction.vector (actualReduced b p l m ch i j) ch.val k)=0
  have hz := MovingDiagonalOdd.actual_reduced_diagonal_zero o ch i j
  rw [CrossComplement.graph_ratio o] at hz
  have hs := graph_actual_reduced_support b p l m
    (OddDerivative.graph_cubic_jet_pivot o)
    (ActualMovingOddBoundary.actual_cubic_pure o).1
    (ActualMovingOddBoundary.actual_cubic_pure o).2 i j
  fin_cases ch
  · rw [CubicReduction.left_basis _ c d hs.1 hs.2.1] at hz
    simpa only [mul_comm] using hz
  · rw [CubicReduction.right_basis _ c d hs.2.2.1 hs.2.2.2] at hz
    simpa only [mul_comm] using hz

theorem actual_full_diagonal (i : Fin 64) :
    (∑ j : Fin 448,graphPacked b p l m j*
      OddJetCoefficient.evalRow c d i j false)=0 := by
  obtain ⟨g,ch,e,rfl⟩ := OddBoundary.rowIndex_surj i
  have hz : (∑ j : Fin 448,
      OddJetCoefficient.evalRow c d (OddBoundary.rowIndex g ch e) j false*
        pack (graphCoefficients b p l m) j)=0 := by
    rw [OddBoundary.eval_pack_contraction,actual_diagonal_matrix]
    rfl
  simpa only [graphPacked,mul_comm] using hz

theorem diagonal_weight_value (i : Fin 64) (j : Fin 448) :
    (OddJetCoefficient.evalRow c d i j false).fst=
      OddJetCoefficient.evalRow (l/b.A) (m/b.A) i j false := by
  change jetFst (OddJetCoefficient.evalRow c d i j false)=_
  rw [OddJetCoefficient.map_evalRow]
  change OddJetCoefficient.evalRow c.fst d.fst i j false=_
  rw [diagonalChartJet_fst,diagonalChartJet_fst]

theorem derivative_eval
    (hconstant : ∀ t,(graphPacked b p l m t).fst=0) (i : Fin 64) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      OddJetCoefficient.evalRow (l/b.A) (m/b.A) i j false)=0 := by
  have ht := OddGraphJetRows.tangent_sum (graphPacked b p l m)
    (fun j => OddJetCoefficient.evalRow c d i j false) hconstant
    (actual_full_diagonal o i)
  simp only [diagonal_weight_value] at ht
  have hv (j : Fin 448) : (graphPacked b p l m j).snd=
      GraphRankElimination.oddDerivative o j := congrFun (graphPacked_snd b p l m) j
  simpa only [hv] using ht

theorem derivative_rows
    (hconstant : ∀ t,(graphPacked b p l m t).fst=0)
    (i : Fin 328) (hi : 264≤i.val) :
    (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
      row (graphOddData o) 0 0 i j)=0 := by
  have h104 : ¬i.val<104 := by omega
  have h168 : ¬i.val<168 := by omega
  have h232 : ¬i.val<232 := by omega
  have h264 : ¬i.val<264 := by omega
  simp only [row,if_neg h104,if_neg h168,if_neg h232,if_neg h264]
  change (∑ j : Fin 448,GraphRankElimination.oddDerivative o j*
    OddJetCoefficient.evalRow (GraphRankCross.graphData o).diagonalC
      (GraphRankCross.graphData o).diagonalD (Fin.ofNat 64 (i.val-264)) j false)=0
  rw [GraphRankPhysical.actual_cross_data]
  simpa [CrossPolynomialOperator.physicalData,div_eq_mul_inv,mul_comm] using
    derivative_eval o hconstant (Fin.ofNat 64 (i.val-264))

end
end Brent.Paper2.Nonlinear.Receiving.ActualOddDiagonalJet
