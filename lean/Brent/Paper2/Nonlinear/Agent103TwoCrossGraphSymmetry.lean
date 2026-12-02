import Brent.Paper2.Nonlinear.Agent77GraphDonorReduction
import Brent.Paper2.Nonlinear.Agent78GraphRemainderAdjugate
import Brent.Paper2.Nonlinear.Agent57GraphAxisSymmetry
import Brent.Paper2.Nonlinear.Agent38ComplementBindingElimination

/-! Agent 67: fixed-source numerator for the antisymmetric graph
remainder. Only the linear remainder is needed for the constant
rank elimination. The donor Q inverse is cleared in dimension four.
The numerator's vanishing itself is NOT asserted here. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent103TwoCrossGraph
open PhysicalSource CubicBalance ActualCrossReduction ActualDonorCancellation
open Agent35CrossComplement Agent57GraphAxis Agent78GraphRemainder
open Agent26CrossBoundary Agent58GraphConstant
open PhysicalReference (rulingRatio refR)
open SpectralCofactorSource (adj4)
open FirstJetPath (diagonalInput)
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The linear remainder is precisely the weighted symmetry defect.
No constant remainder identity is needed. -/
theorem linear_remainder_symmetry (d : AxisData K) (s A p : K)
    (he : d.ea+p*d.ec=0) :
    graphR1 d s A=symmetryDefect d p (-(s+A*p)) := by
  have ha : d.ea= -p*d.ec := by linear_combination he
  unfold graphR1 graphAdj0 graphAdj1 symmetryDefect
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,
    Matrix.smul_apply,smul_eq_mul,ha]
  ring

/-- A single fixed-source matrix, with the donor inverse removed.
The remaining inverse factors are only those of the fixed reference
gauge and raw donor reference; no graph-root evaluation occurs. -/
def symmetryNumerator (b : GraphBase K) (h g k : Fin 2) : M4 :=
  let d := boundaryData b h g k
  let s := cg b.physical
  let A := b.A
  let Qg := block (Q b) g
  Qg.det •
    (first d 1 d.A.transpose 1 d.Ar.transpose-
      first d d.A 1 d.Ar 1+
      d.ec • graphAdj1 d s-
      d.ea • graphAdj0 d s A+(s*d.ea) • graphAdj1 d s)+
    pair1 d (adj4 Qg*v0Num b h g k)-
    pair0 d (adj4 Qg*v1Num b h g k)

/-- Exact physical adjugate certificate target. This proves the
numerator binding, not that the numerator is zero. -/
theorem symmetryNumerator_exact (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    symmetryNumerator b h g k=
      (block (Q b) g).det •
        graphR1 (boundaryData b h g k) (cg b.physical) b.A := by
  let d := boundaryData b h g k
  let Qg := block (Q b) g
  obtain ⟨hv0,hv1⟩ := boundaryV_adjugates b u hd hQ h g k hgk
  change Qg.det • d.V0=adj4 Qg*v0Num b h g k at hv0
  change Qg.det • d.V1=adj4 Qg*v1Num b h g k at hv1
  have hp0 : Qg.det • pair1 d d.V0=
      pair1 d (adj4 Qg*v0Num b h g k) := by
    rw [← hv0]
    simp only [pair1,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  have hp1 : Qg.det • pair0 d d.V1=
      pair0 d (adj4 Qg*v1Num b h g k) := by
    rw [← hv1]
    simp only [pair0,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  change Qg.det •
    (first d 1 d.A.transpose 1 d.Ar.transpose-
      first d d.A 1 d.Ar 1+
      d.ec • graphAdj1 d (cg b.physical)-
      d.ea • graphAdj0 d (cg b.physical) b.A+
      (cg b.physical*d.ea) • graphAdj1 d (cg b.physical))+
    pair1 d (adj4 Qg*v0Num b h g k)-
    pair0 d (adj4 Qg*v1Num b h g k)=_
  rw [← hp0,← hp1]
  change _ = Qg.det • graphR1 d (cg b.physical) b.A
  unfold graphR1 b10 b01
  simp only [smul_add,smul_sub]
  abel

theorem symmetryNumerator_zero_iff (b : GraphBase K)
    (u : GraphReflection.GraphOpen b)
    (hd : (D b.physical 1).det≠0) (hQ : (Q b).det≠0)
    (h g k : Fin 2) (hgk : g≠k) :
    symmetryNumerator b h g k=0 ↔
      graphR1 (boundaryData b h g k) (cg b.physical) b.A=0 := by
  rw [symmetryNumerator_exact b u hd hQ h g k hgk]
  exact nonzero_smul_matrix_iff _ _ (block_det_ne _ (even_Q b hd) hQ g)

/-- Transfer the single fixed-source identity to the original
common-pivot ruling rows. The determinant weights are those in
the archived operator, not the full eight-dimensional determinant. -/
theorem weighted_rows_of_symmetryNumerator {b : GraphBase K} {l m : K}
    (o : OpenChart b (diagonalInput b) l m)
    (hR : (R b.physical 1).det≠0) (hO : (Om b.physical).det≠0)
    (he : EtaDivisionData.etaDen b.physical≠0)
    (hq : (ActualCubic.chartCoeff b l m).ccd≠0) (h g : Fin 2)
    (hz : symmetryNumerator b h g (CrossPolynomialOperator.other g)=0) :
    ∀ i : Fin 16,
      (physicalBoundaryData b l m g).leftDet*crossEntries b l m h g 0 0 i =
      (physicalBoundaryData b l m g).rightDet*crossEntries b l m h g 1 1 i := by
  let k := CrossPolynomialOperator.other g
  let p := rulingRatio b
  let d := actualAxisData b h g k
  have hgk : g≠k := by fin_cases g <;> decide
  have hd := donorRefUnit b o.graph.physical o.donor
  have hlrow : (ActualDonorDivision.Lrow b 1).det≠0 := by
    rw [ActualDonorDivision.Lrow,Matrix.det_mul,Matrix.det_transpose]
    exact mul_ne_zero hR hO
  have hb := boundaryData_exact b o.graph hd hlrow o.r he o.Qunit h g k
  have hn := (symmetryNumerator_zero_iff b o.graph hd o.Qunit h g k hgk).mp hz
  rw [hb] at hn
  have hea : d.ea+p*d.ec=0 :=
    actual_boundary_ratio b o.graph o.donor o.ruling o.p0
  have hs : l+m= -cg b.physical := by simpa [diagonalInput,Input.u] using o.sum
  have hp : l*m= -b.A := by simpa [diagonalInput,Input.u] using o.prod
  have hh : symmetryDefect d p (-(cg b.physical+b.A*p))=0 := by
    rw [← linear_remainder_symmetry d (cg b.physical) b.A p hea]
    exact hn
  have hw := weighted_common_difference d p b.A (cg b.physical) l m hs hp
  rw [hh,smul_zero] at hw
  have hw' := sub_eq_zero.mp hw
  change (1+p*m) • (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
    (1+p*l) • (actualCommonPoly b h g k).map (Polynomial.evalRingHom m) at hw'
  obtain ⟨hL,hM⟩ := actualCommonPoly_both_closed o h g k hR hO he hq
  let Wl := blockAt (Om b.physical*
    (leftMatrix b (diagonalInput b) l m h 0*fixedGauge b)) g k
  let Wm := blockAt (Om b.physical*
    (rightMatrix b (diagonalInput b) l m h 1*fixedGauge b)) g k
  let r := (block (R b.physical 1) g).det
  let dl := (block (refR b l) g).det
  let dm := (block (refR b m) g).det
  have hL' : r • (actualCommonPoly b h g k).map (Polynomial.evalRingHom l)=
      ((1+p*l)*dl) • Wl := by
    rw [hL,smul_smul]
    change (r*actualAxisFactor b l g) • Wl=_
    rw [actualAxisFactor_refDet b o.graph.physical hd hO l g] <;> rfl
  have hM' : r • (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)=
      ((1+p*m)*dm) • Wm := by
    rw [hM,smul_smul]
    change (r*actualAxisFactor b m g) • Wm=_
    rw [actualAxisFactor_refDet b o.graph.physical hd hO m g] <;> rfl
  have hD (x : K) (hx : actualAxisFactor b x g≠0) : 1+p*x≠0 := by
    intro h
    apply hx
    change (1+p*x)*blockF b x g=0
    rw [h,zero_mul]
  have hDl := hD l (actualAxisFactor_unit o g)
  have hDm := hD m (actualAxisFactor_unit o.swapped g)
  have hweight : (1+p*m) • (r •
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom l))=
      (1+p*l) • (r •
      (actualCommonPoly b h g k).map (Polynomial.evalRingHom m)) := by
    have hh := congrArg (fun M : M4 (K:=K) => r • M) hw'
    simpa only [smul_smul,mul_comm r] using hh
  rw [hL',hM',smul_smul,smul_smul] at hweight
  have hcancel : dl • Wl=dm • Wm := by
    apply sub_eq_zero.mp
    apply (nonzero_smul_matrix_iff _ _ (mul_ne_zero hDl hDm)).mp
    rw [smul_sub,smul_smul,smul_smul]
    exact sub_eq_zero.mpr (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hweight)
  let O := block (Om b.physical) g
  let G := block (fixedGauge b) k
  have hOu : O.det≠0 := block_det_ne _ (omega_even _) hO g
  have hGu : G.det≠0 := block_det_ne _ (gauge_even b hR hO)
    (fixedGauge_unit b hR hO) k
  dsimp only [Wl,Wm] at hcancel
  rw [blockAt_left_even _ _ (omega_even _),
    blockAt_left_even _ _ (omega_even _),
    blockAt_right_even _ _ (gauge_even b hR hO),
    blockAt_right_even _ _ (gauge_even b hR hO)] at hcancel
  have hh := congrArg (fun T : M4 (K:=K) => inv O*T*inv G) hcancel
  simp only [Matrix.mul_smul,Matrix.smul_mul] at hh
  have hc (T : M4 (K:=K)) : inv O*(O*(T*G))*inv G=T := by
    calc
      _ = (inv O*O)*T*(G*inv G) := by noncomm_ring
      _ = T := by rw [inv_left _ hOu,inv_right _ hGu,one_mul,mul_one]
  change dl • (inv O*(O*(blockAt (leftMatrix b (diagonalInput b) l m h 0) g k*G))*inv G)=
    dm • (inv O*(O*(blockAt (rightMatrix b (diagonalInput b) l m h 1) g k*G))*inv G) at hh
  rw [hc,hc] at hh
  intro i
  have ee := congrFun (congrFun hh (Fin.ofNat 4 (i.val/4))) (Fin.ofNat 4 i.val)
  change SmallDet.det4 (CrossPolynomialOperator.block (refR b l) g) *
    crossEntries b l m h g 0 0 i =
    SmallDet.det4 (CrossPolynomialOperator.block (refR b m) g) *
    crossEntries b l m h g 1 1 i
  rw [SmallDet.det4_eq,SmallDet.det4_eq]
  fin_cases i <;> exact ee

end

section Graph
open Agent27RankGraph Agent31GraphRankLocal
open Agent31GraphRankPhysical (physicalBase)
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
variable (o : Fin 2)
local instance : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

/-- The graph rank uses only the fixed-source antisymmetric
numerator, not the constant remainder or either pure-axis zero. -/
theorem graph_vector_zero_of_symmetryNumerator
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (he : EtaDivisionData.etaDen (physicalBase o).physical≠0)
    (h g : Fin 2)
    (hz : symmetryNumerator (physicalBase o) h g
      (CrossPolynomialOperator.other g)=0) :
    ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0 := by
  have op : OpenChart (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) :=
    physical_graph_chart o 0 (physicalBase o).A⁻¹
  exact graph_vector_zero_of_weighted o hx hy h g
    (weighted_rows_of_symmetryNumerator op (physical_graph_receiver o)
      (physical_graph_omega o) he (Agent52GraphPivot.graph_ccd_nonzero o) h g hz)

/-- Both actual common-polynomial evaluations follow from the
single fixed antisymmetric numerator by the graph kernel.
The two evaluations use the same common pivot. -/
theorem graph_common_zeros_of_symmetryNumerator
    (hx : (Agent39GraphZeros.pencil (physicalBase o) (graphRoot o)).det≠0)
    (hy : (Agent39GraphZeros.pencil (physicalBase o) (graphOther o)).det≠0)
    (he : EtaDivisionData.etaDen (physicalBase o).physical≠0)
    (h g : Fin 2)
    (hz : symmetryNumerator (physicalBase o) h g
      (CrossPolynomialOperator.other g)=0) :
    (actualCommonPoly (physicalBase o) h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphRoot o))=0 ∧
    (actualCommonPoly (physicalBase o) h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphOther o))=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  let k := CrossPolynomialOperator.other g
  have op : OpenChart b (diagonalInput b) l m :=
    physical_graph_chart o 0 b.A⁻¹
  have hv := graph_vector_zero_of_symmetryNumerator o hx hy he h g hz
  have hblock (s : Fin 2) (j : Fin 5) :
      blockAt (ActualGenericCrossRows.coefficients b (diagonalInput b) l m h s j) g k=0 := by
    apply CrossProjectorBinding.vec_injective
    funext i
    have hh := congrFun hv (column s j i)
    simpa only [ActualGenericCrossRows.actualVector,ActualGenericCrossRows.pack_at,
      Pi.zero_apply,CrossProjectorBinding.vec_zero] using hh
  obtain ⟨hL,hM⟩ := actualCommonPoly_zero_iff_blocks op h g k
    (physical_graph_receiver o) (physical_graph_omega o) he
    (Agent52GraphPivot.graph_ccd_nonzero o)
  constructor
  · apply hL.mpr
    simpa only [ActualGenericCrossRows.coefficients,if_pos rfl] using hblock 0 0
  · apply hM.mpr
    simpa only [ActualGenericCrossRows.coefficients,
      if_neg (show (1 : Fin 2)≠0 by decide)] using hblock 1 1

end Graph
end Brent.Paper2.Nonlinear.Receiving.Agent103TwoCrossGraph
