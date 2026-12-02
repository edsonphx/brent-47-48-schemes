import Brent.Paper2.Nonlinear.Agent57GraphAxisSymmetry
import Brent.Paper2.Nonlinear.Agent78GraphRemainderBoundary
import Brent.Paper2.Nonlinear.Agent38ComplementBindingClosed

/-! Agent 65: exact physical determinant-weighted graph defect.
The Mobius denominator cancels from the physical difference, and the
remaining matrix is the eta-free linear graph remainder. This module
does NOT assert that the remaining graph remainder vanishes. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent101GraphSymmetry
open PhysicalSource CubicBalance ActualCrossReduction ActualDonorCancellation
open Agent35CrossComplement Agent78GraphRemainder Agent57GraphAxis
open PhysicalReference (refR rulingRatio)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The antisymmetric coefficient has no independent Mobius-slope
dependence: the boundary ratio converts it to the linear remainder
of the original, unmultiplied archive numerator. -/
theorem graphR1_eq_defect (d : AxisData K) (s A p : K)
    (he : d.ea+p*d.ec=0) :
    graphR1 d s A=symmetryDefect d p (-(s+A*p)) := by
  have hea : d.ea= -p*d.ec := by linear_combination he
  unfold graphR1 graphAdj0 graphAdj1 symmetryDefect
  ext i j
  simp only [hea,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- The physical ruling difference is exactly the root gap times
the reference determinant times the boundary-only graph remainder.
All scalar and matrix orientations are retained. In particular this
is an identity even when neither physical axis coefficient is zero. -/
theorem weighted_graph_defect_exact {b : GraphBase K} {a z l m : K}
    (o : OpenChart b ⟨0,a,z⟩ l m) (h g k : Fin 2)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) :
    (block (refR b l) g).det • CubicBalance.blockAt
      (Om b.physical*(leftMatrix b ⟨0,a,z⟩ l m h 0*fixedGauge b)) g k -
    (block (refR b m) g).det • CubicBalance.blockAt
      (Om b.physical*(rightMatrix b ⟨0,a,z⟩ l m h 1*fixedGauge b)) g k =
      ((l-m)*(block (R b.physical 1) g).det) •
        graphR1 (boundaryData b h g k) (cg b.physical) b.A := by
  let p := rulingRatio b
  let n := -(cg b.physical+b.A*p)
  let d := actualAxisData b h g k
  let ML := CubicBalance.blockAt
    (Om b.physical*(leftMatrix b ⟨0,a,z⟩ l m h 0*fixedGauge b)) g k
  let MR := CubicBalance.blockAt
    (Om b.physical*(rightMatrix b ⟨0,a,z⟩ l m h 1*fixedGauge b)) g k
  let t := (block (R b.physical 1) g).det
  let tl := (block (refR b l) g).det
  let tm := (block (refR b m) g).det
  let W := graphR1 (boundaryData b h g k) (cg b.physical) b.A
  have hs : l+m= -cg b.physical := by simpa using o.sum
  have hp : l*m= -b.A := by simpa using o.prod
  have hprod : (1+p*l)*(1+p*m)=1+p*n := by
    dsimp [n]
    linear_combination p*hs+p^2*hp
  have hu : 1+p*n≠0 := by
    intro hz
    apply o.mobius
    dsimp [n,p] at hz
    linear_combination -hz
  have hd := donorRefUnit b o.graph.physical o.donor
  have hlrow : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  have hr : d.ea+p*d.ec=0 :=
    actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  have hw : symmetryDefect d p n=W := by
    dsimp [W,n,d]
    rw [boundaryData_exact b o.graph hd hlrow o.r he o.Qunit h g k]
    exact (graphR1_eq_defect (actualAxisData b h g k)
      (cg b.physical) b.A p hr).symm
  have hdif := weighted_common_difference d p b.A (cg b.physical) l m hs hp
  change (1+p*m) • (actualCommonPoly b h g k).map (Polynomial.evalRingHom l) -
    (1+p*l) • (actualCommonPoly b h g k).map (Polynomial.evalRingHom m) =
      ((l-m)*(1+p*n)) • symmetryDefect d p n at hdif
  obtain ⟨hL,hM⟩ := actualCommonPoly_both_closed o h g k hR hO he hq
  rw [hw,hL,hM] at hdif
  change (1+p*m) • (actualAxisFactor b l g • ML) -
    (1+p*l) • (actualAxisFactor b m g • MR) =
      ((l-m)*(1+p*n)) • W at hdif
  have hfl : t*actualAxisFactor b l g=(1+p*l)*tl := by
    simpa [t,tl,p,rulingD] using
      actualAxisFactor_refDet b o.graph.physical hd hO l g
  have hfm : t*actualAxisFactor b m g=(1+p*m)*tm := by
    simpa [t,tm,p,rulingD] using
      actualAxisFactor_refDet b o.graph.physical hd hO m g
  change tl • ML-tm • MR=((l-m)*t) • W
  ext i j
  have e := congrArg (fun M : M4 (K:=K) => M i j) hdif
  change (1+p*m)*(actualAxisFactor b l g*ML i j) -
    (1+p*l)*(actualAxisFactor b m g*MR i j) =
      ((l-m)*(1+p*n))*W i j at e
  change tl*ML i j-tm*MR i j=((l-m)*t)*W i j
  apply mul_left_cancel₀ hu
  calc
    _ = t*((1+p*m)*(actualAxisFactor b l g*ML i j) -
        (1+p*l)*(actualAxisFactor b m g*MR i j)) := by
      rw [← hprod]
      linear_combination -(1+p*m)*ML i j*hfl+(1+p*l)*MR i j*hfm
    _ = t*(((l-m)*(1+p*n))*W i j) := by rw [e]
    _ = _ := by ring

end

section Graph
open Agent27RankSource (K base)
open Agent27RankGraph (baseFieldMap graphRoot graphOther)
open Agent31GraphRankLocal (L)
open Agent31GraphRankPhysical (physicalBase)
open Agent33MarkedDescentNaturality (mapGraph physical_map)
open FirstJetPath (diagonalInput)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq _
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _

/-- Transport the encoded eta denominator only through the actual
fixed-source field embedding, not through a moving-root evaluation. -/
theorem graph_etaDen_ne :
    EtaDivisionData.etaDen (physicalBase o).physical≠0 := by
  let f := baseFieldMap o
  change EtaDivisionData.etaDen (mapGraph f base).physical≠0
  rw [← EtaDivisionData.etaDen_binding]
  have hw : f base.physical.w=(mapGraph f base).physical.w :=
    congrArg PhysicalSource.Base.w (physical_map f base)
  change EtaArchive.denominator (f base.A) (f base.T) (f base.s)
    (f base.r) (f base.z) (mapGraph f base).physical.w≠0
  rw [← hw,← Agent33MarkedDescentPencils.denominator_map]
  exact mapped_ne f _ Agent34PhysicalUnits.eta_den_nonzero

/-- No graph-open or pivot hypotheses remain on the actual two graph
components. This supplies an eta-free expression for the *actual*
ruling defect, not a proof that the expression is zero. -/
theorem actual_graph_defect_exact (h g k : Fin 2) :
    let b := physicalBase o
    let l := graphRoot o
    let m := graphOther o
    (block (refR b l) g).det • CubicBalance.blockAt
      (Om b.physical*(leftMatrix b (diagonalInput b) l m h 0*fixedGauge b)) g k -
    (block (refR b m) g).det • CubicBalance.blockAt
      (Om b.physical*(rightMatrix b (diagonalInput b) l m h 1*fixedGauge b)) g k =
      ((l-m)*(block (R b.physical 1) g).det) •
        graphR1 (boundaryData b h g k) (cg b.physical) b.A := by
  dsimp only
  exact weighted_graph_defect_exact (physical_graph_chart o 0 (physicalBase o).A⁻¹)
    h g k (physical_graph_receiver o) (physical_graph_omega o)
    (graph_etaDen_ne o) (Agent52GraphPivot.graph_ccd_nonzero o)

end Graph
end Brent.Paper2.Nonlinear.Receiving.Agent101GraphSymmetry
