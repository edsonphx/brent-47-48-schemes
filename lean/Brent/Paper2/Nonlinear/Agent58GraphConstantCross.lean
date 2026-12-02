import Brent.Paper2.Nonlinear.Agent39GraphZerosReduced
import Brent.Paper2.Nonlinear.Agent31GraphRankElimination
import Brent.Paper2.Nonlinear.ActualGenericCrossRows
import Brent.Paper2.Nonlinear.Agent52GraphPivot

/-! Constant graph cross elimination. The ruling rows are valid at
order zero if the two physical pure-axis matrices vanish; no
differentiated ruling equation is used. The diagonal rows are actual
graph point evaluations. The archived graph rank theorem then applies
to the constant vector itself, not only to its tangent. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent58GraphConstant
open scoped BigOperators
open PhysicalSource ActualCrossReduction ActualCubic
open FirstJetPath (diagonalInput)
open Agent26CrossBoundary
open CrossProjectorBinding (vec offBlock blockAt8)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def crossEntries (b : GraphBase K) (l m : K) (h g : Fin 2) :
    Fin 2 → Fin 5 → Fin 16 → K :=
  fun s k e => vec (offBlock
    (ActualGenericCrossRows.coefficients b (diagonalInput b) l m h s k) g) e

theorem cross_pack (b : GraphBase K) (l m : K) (h g : Fin 2) :
    packBoundary (crossEntries b l m h g)=
      ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g := rfl

def crossConstant (b : GraphBase K) (p l m : K) (h g : Fin 2) :
    Fin 160 → K :=
  packBoundary (fun s k e =>
    let n := movingReduced b p l m h s
      (Fin.ofNat 8 (4*g.val+e.val/4))
      (Fin.ofNat 8 (4*(CrossPolynomialOperator.other g).val+e.val%4))
    fiveVector (CubicReduction.mapCoeff jetFst n) k)

theorem crossConstant_binding (b : GraphBase K) (p l m : K)
    (h g : Fin 2) (hQ : (Q b).det≠0) :
    crossConstant b p l m h g=
      ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g := by
  rw [← cross_pack]
  unfold crossConstant
  congr 1
  funext s k e
  rw [movingReduced_fst b p l m h s _ _ 0 b.A⁻¹ hQ]
  fin_cases s <;>
    simp [crossEntries,ActualGenericCrossRows.coefficients,diagonalInput,
      vec,offBlock,blockAt8,leftMatrix,rightMatrix,Fin.val_ofNat]

theorem cross_ruling_constant {b : GraphBase K} {l m : K}
    (h g : Fin 2)
    (hL : leftMatrix b (diagonalInput b) l m h 0=0)
    (hM : rightMatrix b (diagonalInput b) l m h 1=0)
    (c d : K) (i : Fin 16) :
    (∑ j,CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (rulingIndex i) j*
        ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g j)=0 := by
  rw [← cross_pack]
  simp_rw [actual_ruling_row]
  rw [ruling_row_action]
  simp [crossEntries,ActualGenericCrossRows.coefficients,hL,hM,vec,offBlock,blockAt8]

theorem cross_diagonal_constant {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m)
    (hx : (Agent39GraphZeros.pencil b l).det≠0)
    (hy : (Agent39GraphZeros.pencil b m).det≠0)
    (hp : (chartCoeff b l m).ccd≠0)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (h g s : Fin 2) (c d : K) (i : Fin 16) :
    (∑ j,CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (diagonalIndex s i) j*
        ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g j)=0 := by
  rw [← cross_pack]
  simp_rw [actual_diagonal_row]
  rw [diagonal_row_action]
  obtain ⟨hc,hd⟩ := physical_diagonal_coordinates b l m g
  rw [hc,hd]
  have hz : evalFive
      (ActualGenericCrossRows.coefficients b (diagonalInput b) l m h s)
      (l/b.physical.A) (m/b.physical.A)=0 := by
    fin_cases s
    · simpa [ActualGenericCrossRows.coefficients,Agent39GraphZeros.coord,
        div_eq_mul_inv,mul_comm] using
        Agent39GraphZeros.diagonal_left_reduced o hx hp hR hO h
    · simpa [ActualGenericCrossRows.coefficients,Agent39GraphZeros.coord,
        div_eq_mul_inv,mul_comm] using
        Agent39GraphZeros.diagonal_right_reduced o hy hp hR hO h
  have e := congrArg (fun M : M8 (K:=K) => vec (offBlock M g) i) hz
  simpa [evalFive,crossEntries,vec,offBlock,blockAt8,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] using e

end

section ConstantRows
open MvPolynomial
variable {K : Type*} [Field K]

/-- Ruling and diagonal templates have no dependence on the free
chart coordinates. This is a polynomial identity, not evaluation
at a finite collection of chart points. -/
theorem cross_row_constant {S : Type*} [CommRing S]
    (a : CrossPolynomialOperator.Data S) (g : Fin 2)
    (c d x y : S) (i : Fin 96) (j : Fin 160) (hi : 48≤i.val) :
    CrossPolynomialOperator.row a g c d i j=
      CrossPolynomialOperator.row a g x y i j := by
  have hn : ¬i.val<48 := by omega
  by_cases h : i.val<64 <;>
    simp [CrossPolynomialOperator.row,hn,h,CrossCoefficient.rulingRow,
      CrossCoefficient.diagonalRow,CrossPolynomialOperator.coefficientData]

theorem cross_poly_constant (a : CrossPolynomialOperator.Data K)
    (g : Fin 2) (i : Fin 96) (j : Fin 160) (hi : 48≤i.val) :
    CrossPolynomialOperator.polyRow a g i j=
      MvPolynomial.C (CrossPolynomialOperator.row a g 0 0 i j) := by
  rw [CrossPolynomialOperator.polyRow,CrossPolynomialOperator.row_map]
  exact cross_row_constant _ _ _ _ _ _ _ _ hi

theorem cross_constant_divisibility (a : CrossPolynomialOperator.Data K)
    (g : Fin 2) (w : Fin 160 → K) (i : Fin 96) (hi : 48≤i.val)
    (hz : ∑ j,CrossPolynomialOperator.row a g 0 0 i j*w j=0) :
    CrossPolynomialOperator.polyCubic a ∣
      ∑ j,w j • CrossPolynomialOperator.polyRow a g i j := by
  have h : (∑ j,w j • CrossPolynomialOperator.polyRow a g i j)=0 := by
    simp only [cross_poly_constant _ _ _ _ hi,MvPolynomial.smul_eq_C_mul,
      ← map_mul,← map_sum]
    rw [show (∑ j,w j*CrossPolynomialOperator.row a g 0 0 i j)=0 by
      simpa only [mul_comm] using hz,map_zero]
  rw [h]
  exact dvd_zero _
end ConstantRows

section ActualGraph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open FirstJetPath (diagonalInput)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Reduction of all constant cross coefficients to the two actual
pure-axis matrices (plus the physical graph open and pencil units).
Uses the existing 160-column graph certificate, not the generic
128-column certificate or a derivative equation. -/
theorem cross_vector_zero_of_axes
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (h : Fin 2)
    (hL : leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h 0=0)
    (hM : rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h 1=0)
    (g : Fin 2) :
    ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let a := CrossPolynomialOperator.physicalData b l m
  let w := ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g
  have hp := Agent52GraphPivot.graph_ccd_nonzero o
  change w=0
  apply Agent31GraphRankCross.graph_cross_kernel o g
  rw [Agent31GraphRankPhysical.actual_cross_data]
  change ∀ i, CrossPolynomialOperator.polyCubic a ∣
    ∑ j,w j • CrossPolynomialOperator.polyRow a g i j
  intro i
  by_cases hi : i.val<48
  · exact ActualGenericCrossRows.interior_divisibility op hp hR hO h g ⟨i.val,hi⟩
  · apply cross_constant_divisibility a g w i (by omega)
    by_cases hr : i.val<64
    · let t : Fin 16 := ⟨i.val-48,by omega⟩
      have ht : rulingIndex t=i := by apply Fin.ext; simp [rulingIndex,t]; omega
      rw [← ht]
      exact cross_ruling_constant h g hL hM 0 0 t
    · let s : Fin 2 := ⟨(i.val-64)/16,by have hlt := i.isLt; omega⟩
      let t : Fin 16 := ⟨(i.val-64)%16,Nat.mod_lt _ (by decide)⟩
      have ht : diagonalIndex s t=i := by
        apply Fin.ext
        simp [diagonalIndex,s,t] <;> omega
      rw [← ht]
      exact cross_diagonal_constant op hx hy hp hR hO h g s 0 0 t

theorem cross_matrices_zero_of_axes
    (op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o))
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (hR : (R (physicalBase o).physical 1).det≠0)
    (hO : (Om (physicalBase o).physical).det≠0)
    (h : Fin 2)
    (hL : leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h 0=0)
    (hM : rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h 1=0) :
    ∀ s k, ActualGenericCrossRows.coefficients (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h s k=0 :=
  ActualGenericCrossRows.zero_of_packed op h
    (cross_vector_zero_of_axes o op hx hy hR hO h hL hM)

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.Agent58GraphConstant
