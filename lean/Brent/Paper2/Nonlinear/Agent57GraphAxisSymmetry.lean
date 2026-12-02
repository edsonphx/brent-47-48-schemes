import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen
import Brent.Paper2.Nonlinear.Agent35CrossComplementPolynomial
import Brent.Paper2.Nonlinear.Agent58GraphConstantCross

/-! Reduce the missing graph ruling equations to one fixed-source
matrix identity per off-diagonal block. This is not a claim that
the fixed-source identity has already been established. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
open PhysicalSource Agent35CrossComplement ActualCrossReduction
open Agent26CrossBoundary Agent58GraphConstant
open FirstJetPath (diagonalInput)
open CrossProjectorBinding (vec offBlock)
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

def symmetryDefect (d : AxisData K) (p n : K) : M4 :=
  b10 d-b01 d+d.ec • (p • c0 d-c1 d-n • c2 d)

/-- The antisymmetric part of the common quadratic on the graph
is a single fixed matrix, independently of the graph root order. -/
theorem weighted_common_difference (d : AxisData K) (p A c l m : K)
    (hs : l+m= -c) (hp : l*m= -A) :
    (1+p*m) • (commonPoly d p (-(c+A*p))).map (Polynomial.evalRingHom l) -
    (1+p*l) • (commonPoly d p (-(c+A*p))).map (Polynomial.evalRingHom m) =
      ((l-m)*(1+p*(-(c+A*p)))) • symmetryDefect d p (-(c+A*p)) := by
  rw [commonPoly_eval,commonPoly_eval]
  have hc : c= -(l+m) := by linear_combination hs
  have ha : A= -(l*m) := by linear_combination hp
  rw [hc,ha]
  unfold symmetryDefect coeff0 coeff1 coeff2
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem weighted_common_symmetry_iff (d : AxisData K) (p A c l m : K)
    (hs : l+m= -c) (hp : l*m= -A)
    (hne : l≠m) (hu : 1+p*(-(c+A*p))≠0) :
    (1+p*m) • (commonPoly d p (-(c+A*p))).map (Polynomial.evalRingHom l) =
    (1+p*l) • (commonPoly d p (-(c+A*p))).map (Polynomial.evalRingHom m)
      ↔ symmetryDefect d p (-(c+A*p))=0 := by
  rw [← sub_eq_zero,weighted_common_difference d p A c l m hs hp]
  constructor
  · intro hz
    ext i j
    have e := congrFun (congrFun hz i) j
    change ((l-m)*(1+p*(-(c+A*p)))) * symmetryDefect d p (-(c+A*p)) i j=0 at e
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (sub_ne_zero.mpr hne) hu)
  · intro hz
    rw [hz,smul_zero]

/-- Rank elimination needs the sixteen weighted ruling equations,
not separate vanishing assumptions on the two 8x8 axis matrices. -/
theorem cross_ruling_of_weighted {b : GraphBase K} {l m : K}
    (h g : Fin 2)
    (hw : ∀ i : Fin 16,
      (physicalBoundaryData b l m g).leftDet*crossEntries b l m h g 0 0 i =
      (physicalBoundaryData b l m g).rightDet*crossEntries b l m h g 1 1 i)
    (c d : K) (i : Fin 16) :
    (∑ j,CrossPolynomialOperator.row (CrossPolynomialOperator.physicalData b l m)
      g c d (rulingIndex i) j*
      ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g j)=0 := by
  rw [← cross_pack]
  simp_rw [actual_ruling_row]
  rw [ruling_row_action,hw i,sub_self]

end

section ActualGraph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
open scoped BigOperators
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem graph_vector_zero_of_weighted
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (h g : Fin 2)
    (hw : ∀ i : Fin 16,
      (physicalBoundaryData (physicalBase o) (graphRoot o) (graphOther o) g).leftDet*
        crossEntries (physicalBase o) (graphRoot o) (graphOther o) h g 0 0 i =
      (physicalBoundaryData (physicalBase o) (graphRoot o) (graphOther o) g).rightDet*
        crossEntries (physicalBase o) (graphRoot o) (graphOther o) h g 1 1 i) :
    ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let a := CrossPolynomialOperator.physicalData b l m
  let w := ActualGenericCrossRows.actualVector b (diagonalInput b) l m h g
  have op : OpenChart b (diagonalInput b) l m := by
    exact physical_graph_chart o 0 b.A⁻¹
  have hp := Agent52GraphPivot.graph_ccd_nonzero o
  have hR := physical_graph_receiver o
  have hO := physical_graph_omega o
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
      exact cross_ruling_of_weighted h g hw 0 0 t
    · let s : Fin 2 := ⟨(i.val-64)/16,by have hlt := i.isLt; omega⟩
      let t : Fin 16 := ⟨(i.val-64)%16,Nat.mod_lt _ (by decide)⟩
      have ht : diagonalIndex s t=i := by
        apply Fin.ext
        simp [diagonalIndex,s,t] <;> omega
      rw [← ht]
      exact cross_diagonal_constant op hx hy hp hR hO h g s 0 0 t

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
