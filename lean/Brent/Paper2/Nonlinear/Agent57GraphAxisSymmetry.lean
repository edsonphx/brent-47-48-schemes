import Brent.Paper2.Nonlinear.Agent57GraphAxisOpen
import Brent.Paper2.Nonlinear.Agent35CrossComplementPolynomial
import Brent.Paper2.Nonlinear.Agent58GraphConstantCross
import Brent.Paper2.Nonlinear.Agent38ComplementBindingElimination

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

/-- Bind the fixed-source symmetry defect to the ACTUAL constant
ruling rows. The two Mobius factors and the fixed receiver determinant
must be retained until the gauges and weights have been compared.
In particular neither graph pure-axis value is assumed zero. -/
theorem graph_weighted_ruling_of_symmetry {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m)
    (hs : l+m= -cg b.physical) (hp : l*m= -b.A)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) (h g : Fin 2)
    (hz : symmetryDefect (actualAxisData b h g (CrossPolynomialOperator.other g))
      (PhysicalReference.rulingRatio b)
      (-(cg b.physical+b.A*PhysicalReference.rulingRatio b))=0) :
    ∀ i : Fin 16,
      (physicalBoundaryData b l m g).leftDet*crossEntries b l m h g 0 0 i =
      (physicalBoundaryData b l m g).rightDet*crossEntries b l m h g 1 1 i := by
  let k := CrossPolynomialOperator.other g
  let p := PhysicalReference.rulingRatio b
  let dl := 1+p*l
  let dm := 1+p*m
  let d0 := (CrossPolynomialOperator.block (R b.physical 1) g).det
  let dL := (CrossPolynomialOperator.block (PhysicalReference.refR b l) g).det
  let dM := (CrossPolynomialOperator.block (PhysicalReference.refR b m) g).det
  let L := leftMatrix b (diagonalInput b) l m h 0
  let M := rightMatrix b (diagonalInput b) l m h 1
  let F := fun N : M8 (K:=K) =>
    CubicBalance.blockAt (Om b.physical*(N*fixedGauge b)) g k
  let P := (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)
  let Q := (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)
  have hd := CubicBalance.donorRefUnit b o.graph.physical o.donor
  have hdl : dl≠0 := ActualDonorCancellation.rulingD_ne b p l m
    (ActualDonorCancellation.actual_ruling_roots b (diagonalInput b)
      l m o.p0 o.sum o.prod).1 o.mobius
  have hdm : dm≠0 := ActualDonorCancellation.rulingD_ne b p m l
    (ActualDonorCancellation.actual_ruling_roots b (diagonalInput b)
      m l o.swapped.p0 o.swapped.sum o.swapped.prod).1 o.mobius
  have hu : 1+p*(-(cg b.physical+b.A*p))≠0 := by
    intro hzero
    apply o.mobius
    change p*cg b.physical+b.A*p^2-1=0
    linear_combination -hzero
  have hw : dm • P=dl • Q :=
    (weighted_common_symmetry_iff (actualAxisData b h g k) p b.A
      (cg b.physical) l m hs hp o.distinct hu).mpr hz
  obtain ⟨hl,hm⟩ := actualCommonPoly_both_closed o h g k hR hO he hq
  change P=actualAxisFactor b l g • F L at hl
  change Q=actualAxisFactor b m g • F M at hm
  have h0 : d0 • P=(dl*dL) • F L := by
    rw [hl,smul_smul]
    change ((CrossPolynomialOperator.block (R b.physical 1) g).det*
      actualAxisFactor b l g) • F L=_
    exact congrArg (fun a : K => a • F L)
      (actualAxisFactor_refDet b o.graph.physical hd hO l g)
  have h1 : d0 • Q=(dm*dM) • F M := by
    rw [hm,smul_smul]
    change ((CrossPolynomialOperator.block (R b.physical 1) g).det*
      actualAxisFactor b m g) • F M=_
    exact congrArg (fun a : K => a • F M)
      (actualAxisFactor_refDet b o.graph.physical hd hO m g)
  have hg : (dl*dm) • (dL • F L)=(dl*dm) • (dM • F M) := by
    calc
      _ = dm • (d0 • P) := by rw [h0]; module
      _ = d0 • (dm • P) := by module
      _ = d0 • (dl • Q) := by rw [hw]
      _ = dl • (d0 • Q) := by module
      _ = _ := by rw [h1]; module
  have hscaled : (dl*dm) • (dL • F L-dM • F M)=0 := by
    rw [smul_sub,hg,sub_self]
  have hdiff := (nonzero_smul_matrix_iff _ _
    (mul_ne_zero hdl hdm)).mp hscaled
  have hF : F (dL • L-dM • M)=0 := by
    change CubicBalance.blockAt
      (Om b.physical*((dL • L-dM • M)*fixedGauge b)) g k=0
    simp only [Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_sub,Matrix.mul_smul]
    exact hdiff
  have hraw := (fixedGauge_block_zero_iff b (dL • L-dM • M) hR hO g k).mp hF
  have hblocks : dL • CubicBalance.blockAt L g k =
      dM • CubicBalance.blockAt M g k := by
    apply sub_eq_zero.mp
    exact hraw
  intro i
  have hentry := congrFun (congrArg (fun N : M4 (K:=K) => vec N) hblocks) i
  change dL*vec (CubicBalance.blockAt L g k) i =
    dM*vec (CubicBalance.blockAt M g k) i at hentry
  change SmallDet.det4 (CrossPolynomialOperator.block (PhysicalReference.refR b l) g)*
    vec (CubicBalance.blockAt L g k) i =
    SmallDet.det4 (CrossPolynomialOperator.block (PhysicalReference.refR b m) g)*
    vec (CubicBalance.blockAt M g k) i
  rw [SmallDet.det4_eq,SmallDet.det4_eq]
  exact hentry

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

/-- Transfer the original integer eta denominator through the
injective graph-field embedding, not through specialization at a
moving-root value. This discharges the regularity premise for the
physical constant-vector elimination. -/
theorem graph_etaDen_nonzero :
    EtaDivisionData.etaDen (physicalBase o).physical≠0 := by
  let f := Agent27RankGraph.baseFieldMap o
  have hmap : f (EtaDivisionData.etaDen Agent27RankSource.base.physical)=
      EtaDivisionData.etaDen (physicalBase o).physical := by
    simp only [← EtaDivisionData.etaDen_binding,EtaArchive.denominator,
      Agent34PhysicalUnits.eta_eval_map]
    rw [Agent31GraphRankPhysical.physicalBase,Agent31GraphRankPhysical.physical_map]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← hmap]
  exact mapped_ne f _ ordered_etaDen_nonzero

/-- The same constant-vector elimination now consumes the fixed-source
defect itself, not a second independent weighted-ruling hypothesis.
Only the two pencil opens and the actual fixed-source symmetry remain. -/
theorem graph_vector_zero_of_symmetry
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (h g : Fin 2)
    (hz : symmetryDefect
      (actualAxisData (physicalBase o) h g (CrossPolynomialOperator.other g))
      (PhysicalReference.rulingRatio (physicalBase o))
      (-(cg (physicalBase o).physical+
        (physicalBase o).A*PhysicalReference.rulingRatio (physicalBase o)))=0) :
    ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0 := by
  apply graph_vector_zero_of_weighted o hx hy h g
  exact graph_weighted_ruling_of_symmetry
    (physical_graph_chart o 0 (physicalBase o).A⁻¹)
    (physical_graph_sum o) (physical_graph_prod o)
    (physical_graph_receiver o) (physical_graph_omega o) (graph_etaDen_nonzero o)
    (Agent52GraphPivot.graph_ccd_nonzero o) h g hz

end ActualGraph
end Brent.Paper2.Nonlinear.Receiving.Agent57GraphAxis
