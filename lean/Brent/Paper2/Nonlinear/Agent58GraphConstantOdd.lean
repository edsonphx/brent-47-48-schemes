import Brent.Paper2.Nonlinear.Agent58GraphConstantCross
import Brent.Paper2.Nonlinear.Agent41OddDerivativeConstant
import Brent.Paper2.Nonlinear.Agent44OddClosureEvaluation
import Brent.Paper2.Nonlinear.Agent51GraphBoundaryCubic

/-! The constant odd vector at the actual graph point. The graph
rank certificate is reused at order zero. In particular the finite
boundary premise is an identity in the true quadratic algebra, not
a residue evaluation, and the cubic ruling premise is at order zero. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent58GraphConstant
open scoped BigOperators
open PhysicalSource ActualCubic ActualCrossReduction ActualNumerators
open ActualCrossQuotient
open FirstJetPath (diagonalInput)
open Agent29FinalRemainder (packed coefficient reduced)
open Agent44OddClosure (evalIndex evalIndex_decode selectedMon eval_contraction)
open Agent28OddJetCoefficients (physIndex)
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open Agent31GraphRankOdd (graphOddData)
open Agent31GraphRankOddOperator (polyRow polyEquation row)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

section Generic
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem odd_packed_entry (b : GraphBase K) (v : Input K) (l m : K)
    (g ch : Fin 2) (k : Fin 7) (e : Fin 16) :
    packed b v l m (Agent32OddInterior.column g ch k e)=
      coefficient b v l m ch k
        (physIndex g (Fin.ofNat 4 (e.val/4)))
        (physIndex g (Fin.ofNat 4 e.val)) := by
  have he : Agent32OddInterior.column g ch k e=
      Agent28OddJetCoefficients.column g ch k
        (Fin.ofNat 4 (e.val/4)) (Fin.ofNat 4 e.val) := by
    apply Fin.ext
    have ht := e.isLt
    simp [Agent32OddInterior.column,Agent28OddJetCoefficients.column,
      Fin.val_ofNat] <;> omega
  rw [he]
  exact Agent29FinalRemainder.packed_column _ _ _ _ _ _ _ _ _

theorem odd_infinity_entry {b : GraphBase K} {v : Input K} {l m : K}
    (op : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (g ch : Fin 2) (e : Fin 16) :
    (∑ k : Fin 7,packed b v l m (Agent32OddInterior.column g ch k e)*
      selectedMon (mixRight (EtaArchive.actualSource b) l m 0)
        (-mixLeft (EtaArchive.actualSource b) l m 0) ch k true)=0 := by
  let i := physIndex g (Fin.ofNat 4 (e.val/4))
  let j := physIndex g (Fin.ofNat 4 e.val)
  let n := reduced b v l m ch i j
  have hp : n.ccd=0 := CubicReduction.leading_zero _ _ hq
  have ht := Agent29FinalOddRows.actual_infinity_both op i j
  simp_rw [odd_packed_entry]
  change (∑ k : Fin 7,CubicReduction.vector n ch.val k*
    selectedMon _ _ ch k true)=0
  fin_cases ch
  · have ho : n.ddd=0 := Agent29FinalRemainder.left_pure op i j
    have hz : ActualOddInfinity.top n _ _=0 := ht.1
    rw [ActualOddInfinity.left_top_row n _ _ hp ho] at hz
    simp [selectedMon,OddJetCoefficient.mon,CubicReduction.vector,Fin.sum_univ_succ]
    <;> linear_combination hz
  · have ho : n.ccc=0 := Agent29FinalRemainder.right_pure op i j
    have hz : ActualOddInfinity.top n _ _=0 := ht.2
    rw [ActualOddInfinity.right_top_row n _ _ hp ho] at hz
    simp [selectedMon,OddJetCoefficient.mon,CubicReduction.vector,Fin.sum_univ_succ]
    <;> linear_combination hz

theorem odd_infinity_eval {b : GraphBase K} {v : Input K} {l m : K}
    (op : OpenChart b v l m) (hq : (chartCoeff b l m).ccd≠0)
    (i : Fin 64) :
    (∑ j : Fin 448,packed b v l m j*
      OddJetCoefficient.evalRow (mixRight (EtaArchive.actualSource b) l m 0)
        (-mixLeft (EtaArchive.actualSource b) l m 0) i j true)=0 := by
  rw [← evalIndex_decode i,eval_contraction]
  exact odd_infinity_entry op hq _ _ _

theorem odd_diagonal_eval {b : GraphBase K} {l m : K}
    (op : OpenChart b (diagonalInput b) l m)
    (hq : (chartCoeff b l m).ccd≠0)
    (hx : (Agent39GraphZeros.pencil b l).det≠0)
    (hy : (Agent39GraphZeros.pencil b m).det≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (t : Fin 64) :
    (∑ j : Fin 448,packed b (diagonalInput b) l m j*
      OddJetCoefficient.evalRow (Agent39GraphZeros.coord b l)
        (Agent39GraphZeros.coord b m) t j false)=0 := by
  rw [← evalIndex_decode t,eval_contraction]
  let g : Fin 2 := Fin.ofNat 2 (t.val/32)
  let ch : Fin 2 := Fin.ofNat 2 (t.val/16)
  let e : Fin 16 := Fin.ofNat 16 t.val
  let i := physIndex g (Fin.ofNat 4 (e.val/4))
  let j := physIndex g (Fin.ofNat 4 e.val)
  have hz : CubicReduction.eval (reduced b (diagonalInput b) l m ch i j)
      (Agent39GraphZeros.coord b l) (Agent39GraphZeros.coord b m)=0 := by
    fin_cases ch
    · exact Agent39GraphZeros.diagonal_odd_left_reduced op hx hR hO i j
    · exact Agent39GraphZeros.diagonal_odd_right_reduced op hy hR hO i j
  have hb := Agent29FinalRemainder.mapped_basis (RingHom.id K) op hq ch i j
    (Agent39GraphZeros.coord b l) (Agent39GraphZeros.coord b m)
  have hb' : CubicReduction.eval (reduced b (diagonalInput b) l m ch i j)
      (Agent39GraphZeros.coord b l) (Agent39GraphZeros.coord b m)=
      ∑ k : Fin 7,OddJetCoefficient.mon (Agent39GraphZeros.coord b l)
        (Agent39GraphZeros.coord b m) ch.val k*
        coefficient b (diagonalInput b) l m ch k i j := by
    simpa [CubicReduction.mapCoeff,CubicReduction.eval] using hb
  simp only [odd_packed_entry,selectedMon,Bool.false_and,if_false]
  simpa only [mul_comm] using hb'.symm.trans hz
end Generic

section Graph
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

def oddConstant : Fin 448 → L o :=
  packed (physicalBase o) (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o)

theorem oddConstant_infinity
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (i : Fin 328) (hi : 168≤i.val) (hj : i.val<232) :
    (∑ j : Fin 448,oddConstant o j*row (graphOddData o) 0 0 i j)=0 := by
  have h104 : ¬i.val<104 := by omega
  have h168 : ¬i.val<168 := by omega
  simp only [row,if_neg h104,if_neg h168,if_pos hj]
  change (∑ j : Fin 448,oddConstant o j*
    OddJetCoefficient.evalRow (Agent31GraphRankBoundary.em o)
      (-Agent31GraphRankBoundary.el o) (Fin.ofNat 64 (i.val-168)) j true)=0
  rw [Agent51GraphBoundary.em_physical,Agent51GraphBoundary.el_physical]
  exact odd_infinity_eval op (Agent52GraphPivot.graph_ccd_nonzero o) _

theorem oddConstant_diagonal
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (i : Fin 328) (hi : 264≤i.val) :
    (∑ j : Fin 448,oddConstant o j*row (graphOddData o) 0 0 i j)=0 := by
  have h104 : ¬i.val<104 := by omega
  have h168 : ¬i.val<168 := by omega
  have h232 : ¬i.val<232 := by omega
  have h264 : ¬i.val<264 := by omega
  simp only [row,if_neg h104,if_neg h168,if_neg h232,if_neg h264]
  change (∑ j : Fin 448,oddConstant o j*
    OddJetCoefficient.evalRow (Agent31GraphRankCross.graphData o).diagonalC
      (Agent31GraphRankCross.graphData o).diagonalD (Fin.ofNat 64 (i.val-264)) j false)=0
  rw [Agent31GraphRankPhysical.actual_cross_data]
  simpa [CrossPolynomialOperator.physicalData,Agent39GraphZeros.coord,
    div_eq_mul_inv,mul_comm] using odd_diagonal_eval op
      (Agent52GraphPivot.graph_ccd_nonzero o) hx hy hR hO (Fin.ofNat 64 (i.val-264))

/-- The complete constant odd kernel now requires only the interior
identities, the true finite boundary and the constant cubic ruling.
The infinity and diagonal equations are discharged by the actual
physical remainder, independently of any first derivative. -/
theorem oddConstant_zero
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (interior : ∀ i : Fin 328,i.val<104 →
      polyEquation (graphOddData o) i ∣
        ∑ j : Fin 448,oddConstant o j • polyRow (graphOddData o) i j)
    (finiteBoundary : ∀ i : Fin 64,
      AdjoinRoot.mk (Agent31GraphRankElimination.boundaryQuadratic o)
        (Agent31GraphRankElimination.boundaryNumerator o (oddConstant o) i)=0)
    (cubicRuling : ∀ i : Fin 328,232≤i.val → i.val<264 →
      ∑ j : Fin 448,oddConstant o j*row (graphOddData o) 0 0 i j=0) :
    oddConstant o=0 := by
  apply Agent31GraphRankElimination.odd_kernel_of_rows o _ interior finiteBoundary
  intro i hi
  by_cases h1 : i.val<232
  · exact oddConstant_infinity o op i hi h1
  by_cases h2 : i.val<264
  · exact cubicRuling i (by omega) h2
  · exact oddConstant_diagonal o op hx hy hR hO i (by omega)

end Graph
end
end Brent.Paper2.Nonlinear.Receiving.Agent58GraphConstant
