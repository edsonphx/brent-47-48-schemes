import Brent.Paper2.Nonlinear.Agent137GraphCertificateMovedRegular
import Brent.Paper2.Nonlinear.Agent101GraphSymmetryDefect
import Brent.Paper2.Nonlinear.Agent52GraphPivot

/-! Agent 101: the explicit C161 chord points are all regular on the
actual ordered graph component. The cross polynomial vanishes by
exact characteristic-zero interpolation. The modular tests are
strictly unit and rank certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.Agent137GraphCertificate
open scoped BigOperators
open PhysicalSource CubicBalance ActualCrossReduction ActualDonorCancellation
open Agent70GraphAxisCertificate ActualNumerators ModularRegularAt
open Agent35CrossComplement Agent78GraphRemainder Agent57GraphAxis
open Agent27RankSource (anchor E)
open Agent27RankGraph (graphRoot graphOther)
open Agent31GraphRankLocal (L context regular_ne)
open Agent31GraphRankPhysical (physicalBase)
open FirstJetPath (diagonalInput)
open PhysicalReference (refR refU refJ0 refJ1)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem originalAt (o : Fin 2) :
    MovedRegular.SourceAt (context o) (physicalBase o) (MovedRegular.markedBase 0) :=
  ⟨Agent31GraphRankCross.transport_at o (Agent27RankPhysical.A_regular o),
   Agent31GraphRankCross.transport_at o (Agent27RankPhysical.T_regular o),
   Agent31GraphRankCross.transport_at o (Agent27RankPhysical.s_regular o),
   Agent31GraphRankCross.transport_at o (Agent27RankPhysical.r_regular o),
   Agent31GraphRankCross.transport_at o (Agent27RankPhysical.z_regular o),
   Agent31GraphRankCross.transport_at o (Agent27RankPhysical.y_regular o)⟩

theorem originalGaugeAt (o : Fin 2) :
    MovedRegular.GaugeAt (context o) (gauge (physicalBase o)) (gauge anchor) :=
  MovedRegular.gauge_regular (context o) 0 (physicalBase o) (originalAt o)

def gp (o : Fin 2) (n : Fin 6) : L o × L o :=
  samples (physicalBase o).z (gauge (physicalBase o)).h (gauge (physicalBase o)).d n
def gp0 (n : Fin 6) : E × E :=
  samples anchor.z (gauge anchor).h (gauge anchor).d n

theorem graph_sample_certificate (o : Fin 2) :
    (∀ n : Fin 6, PointAt (context o) (gp o n) (gp0 n)) ∧
    (∀ n : Fin 6, onCurve (physicalBase o).z (gauge (physicalBase o)).h
      (gauge (physicalBase o)).d (gp o n)) ∧
    (sampleMatrix (physicalBase o).z (gauge (physicalBase o)).h
      (gauge (physicalBase o)).d).det≠0 := by
  let z := (physicalBase o).z
  let h := (gauge (physicalBase o)).h
  let d := (gauge (physicalBase o)).d
  let z0 := anchor.z
  let h0 := (gauge anchor).h
  let d0 := (gauge anchor).d
  obtain ⟨_,_,_,_,_,hh,hd,_,_,_⟩ := originalGaugeAt o
  have hz := (originalAt o).z
  have h1 : PointAt (context o) (p1 : L o × L o) (p1 : E × E) := p1_at _
  have h2 : PointAt (context o) (p2 z) (p2 z0) := p2_at _ hz (by decide)
  have h3 : PointAt (context o) (p3 h) (p3 h0) := p3_at _ hh (by decide)
  have ha4 := chordA_at (context o) hz hh hd h2 h3
  have h4 : PointAt (context o) (p4 z h d) (p4 z0 h0 d0) :=
    third_at _ hz hh hd h2 h3 (by decide)
  have ha5 := chordA_at (context o) hz hh hd h1 h4
  have h5 : PointAt (context o) (p5 z h d) (p5 z0 h0 d0) :=
    third_at _ hz hh hd h1 h4 (by decide)
  have ha6 := chordA_at (context o) hz hh hd h2 h5
  have h6 : PointAt (context o) (p6 z h d) (p6 z0 h0 d0) :=
    third_at _ hz hh hd h2 h5 (by decide)
  have ha7 := chordA_at (context o) hz hh hd h1 h6
  have h7 : PointAt (context o) (p7 z h d) (p7 z0 h0 d0) :=
    third_at _ hz hh hd h1 h6 (by decide)
  have u2 : 2*(z+1)≠0 := regular_ne o
    (ModularRegularAt.mul (context o) (ModularRegularAt.nat (context o) 2)
      (ModularRegularAt.add (context o) hz (ModularRegularAt.one (context o)))) (by decide)
  have u3 : h≠0 := regular_ne o hh (by decide)
  have q1 := p1_on z h d
  have q2 := p2_on z h d u2
  have q3 := p3_on z h d u3
  have q4 : onCurve z h d (p4 z h d) :=
    third_on z h d _ _ q2 q3 (regular_ne o ha4 (by decide))
  have q5 : onCurve z h d (p5 z h d) :=
    third_on z h d _ _ q1 q4 (regular_ne o ha5 (by decide))
  have q6 : onCurve z h d (p6 z h d) :=
    third_on z h d _ _ q2 q5 (regular_ne o ha6 (by decide))
  have q7 : onCurve z h d (p7 z h d) :=
    third_on z h d _ _ q1 q6 (regular_ne o ha7 (by decide))
  have hs : ∀ i : Fin 6, PointAt (context o) (samples z h d i) (samples z0 h0 d0 i) := by
    intro i
    fin_cases i <;> first | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7
  refine ⟨hs,?_,?_⟩
  · intro i
    fin_cases i <;> first | exact q2 | exact q3 | exact q4 | exact q5 | exact q6 | exact q7
  · exact regular_ne o (matrix_det (context o) (sampleMatrix_at (context o) hs)) (by decide)

theorem gp_at (o : Fin 2) (n : Fin 6) : PointAt (context o) (gp o n) (gp0 n) :=
  (graph_sample_certificate o).1 n

theorem gp_phi (o : Fin 2) (n : Fin 6) :
    planePhi (physicalBase o) (gp o n).1 (gp o n).2=0 :=
  (graph_sample_certificate o).2.1 n

theorem gp_E_at (o : Fin 2) (n : Fin 6) :
    At (context o) (planeE (physicalBase o) (gp o n).1 (gp o n).2)
      (planeE anchor (gp0 n).1 (gp0 n).2) := by
  let C := context o
  obtain ⟨_,_,_,_,_,hh,hd,_,_,_⟩ := originalGaugeAt o
  obtain ⟨ha,ht⟩ := gp_at o n
  exact ModularRegularAt.add C
    (ModularRegularAt.add C (ModularRegularAt.pow C ha 2)
      (ModularRegularAt.mul C (ModularRegularAt.mul C hh ha) ht))
    (ModularRegularAt.mul C hd (ModularRegularAt.pow C ht 2))

theorem gp_D_at (o : Fin 2) (n : Fin 6) :
    At (context o) (planeD (physicalBase o) (gp o n).1 (gp o n).2)
      (planeD anchor (gp0 n).1 (gp0 n).2) := by
  let C := context o
  obtain ⟨_,_,_,_,_,hh,_,_,_,_⟩ := originalGaugeAt o
  obtain ⟨ha,ht⟩ := gp_at o n
  exact ModularRegularAt.add C
    (ModularRegularAt.add C
      (ModularRegularAt.add C (ModularRegularAt.one C)
        (ModularRegularAt.mul C (ModularRegularAt.nat C 2) ha))
      (ModularRegularAt.mul C hh ht)) (gp_E_at o n)

theorem gp_Dt_at (o : Fin 2) (n : Fin 6) :
    At (context o) (planeDt (physicalBase o) (gp o n).1 (gp o n).2)
      (planeDt anchor (gp0 n).1 (gp0 n).2) := by
  let C := context o
  exact ModularRegularAt.add C (gp_D_at o n)
    (ModularRegularAt.mul C (originalAt o).z
      (ModularRegularAt.add C (gp_at o n).1 (gp_E_at o n)))

theorem gp_Lg_at (o : Fin 2) (n : Fin 6) :
    At (context o) (planeLg (physicalBase o) (gp o n).1 (gp o n).2)
      (planeLg anchor (gp0 n).1 (gp0 n).2) := by
  let C := context o
  obtain ⟨_,_,_,_,_,hh,_,_,_,_⟩ := originalGaugeAt o
  obtain ⟨ha,ht⟩ := gp_at o n
  have hz := (originalAt o).z
  exact ModularRegularAt.add C
    (ModularRegularAt.add C (ModularRegularAt.one C)
      (ModularRegularAt.mul C (ModularRegularAt.nat C 2) ha))
    (ModularRegularAt.div C
      (ModularRegularAt.mul C (ModularRegularAt.mul C hz hh) ht)
      (ModularRegularAt.add C hz (ModularRegularAt.one C)) (by decide))

theorem gp_D_ne (o : Fin 2) (n : Fin 6) :
    planeD (physicalBase o) (gp o n).1 (gp o n).2≠0 :=
  regular_ne o (gp_D_at o n) (by fin_cases n <;> decide)

theorem gp_Dt_ne (o : Fin 2) (n : Fin 6) :
    planeDt (physicalBase o) (gp o n).1 (gp o n).2≠0 :=
  regular_ne o (gp_Dt_at o n) (by fin_cases n <;> decide)

theorem gp_Lg_ne (o : Fin 2) (n : Fin 6) :
    planeLg (physicalBase o) (gp o n).1 (gp o n).2≠0 :=
  regular_ne o (gp_Lg_at o n) (by fin_cases n <;> decide)

def gm (o : Fin 2) (n : Fin 6) : GraphBase (L o) :=
  movedBase (physicalBase o) (gp o n).1 (gp o n).2

theorem gm_at (o : Fin 2) (n : Fin 6) :
    MovedRegular.SourceAt (context o) (gm o n) (MovedRegular.markedBase n.succ) := by
  let C := context o
  have hs := originalAt o
  have ha := (gp_at o n).1
  have ht := (gp_at o n).2
  have he := gp_E_at o n
  have hd := gp_D_at o n
  have hsum := ModularRegularAt.add C ha he
  have hz := ModularRegularAt.div C (ModularRegularAt.mul C hs.z hsum) hd
    (by fin_cases n <;> decide)
  have hy := ModularRegularAt.div C
    (ModularRegularAt.add C (ModularRegularAt.mul C hs.y hsum) ht) hd
    (by fin_cases n <;> decide)
  exact ⟨hs.A,hs.T,hs.s,hs.r,hz,hy⟩

theorem gm_open (o : Fin 2) (n : Fin 6) : GraphReflection.GraphOpen (gm o n) :=
  MovedRegular.graph_open (context o) n.succ (gm o n) (gm_at o n)

theorem gm_delta (o : Fin 2) (n : Fin 6) : DonorAlgebra.delta (gm o n).physical≠0 :=
  MovedRegular.donor_delta_nonzero (context o) n.succ (gm o n) (gm_at o n)

theorem gp_coord_at (o : Fin 2) (n : Fin 6) {l : L o} {l0 : E}
    (hl : At (context o) l l0) :
    At (context o) (coord (physicalBase o) l (gp o n).1 (gp o n).2)
      (coord anchor l0 (gp0 n).1 (gp0 n).2) := by
  let C := context o
  obtain ⟨hB,_,hV,_,hJ,_,_,ha,hb,_⟩ := originalGaugeAt o
  obtain ⟨hx,ht⟩ := gp_at o n
  have hF := matrix_inv C (matrix_mul C hV hJ) (by decide)
  have hD := matrix_add C
    (matrix_smul C (ModularRegularAt.sub C hx ha) (matrix_one C))
    (matrix_smul C (ModularRegularAt.sub C ht hb) hB)
  have hM := matrix_mul C hF hD
  exact ModularRegularAt.add C (hM 0 0) (ModularRegularAt.mul C (hM 1 0) hl)

theorem gp_left_unit (o : Fin 2) (n : Fin 6) :
    (refR (physicalBase o) (graphRoot o)+
      coord (physicalBase o) (graphRoot o) (gp o n).1 (gp o n).2 •
        refU (physicalBase o) (graphRoot o)).det≠0 := by
  have hr := (Agent31GraphRankCross.left_regular o).r
  have hu := (Agent31GraphRankCross.left_regular o).u
  rw [Agent52GraphPivot.physical_refR] at hr
  rw [Agent52GraphPivot.physical_refU] at hu
  have hc := gp_coord_at o n (Agent31GraphRankLocal.root_regular o)
  exact regular_ne o (matrix_det (context o) (matrix_add (context o) hr
    (matrix_smul (context o) hc hu))) (by fin_cases o <;> fin_cases n <;> decide)

theorem gp_right_unit (o : Fin 2) (n : Fin 6) :
    (refR (physicalBase o) (graphOther o)+
      coord (physicalBase o) (graphOther o) (gp o n).1 (gp o n).2 •
        refU (physicalBase o) (graphOther o)).det≠0 := by
  have hr := (Agent31GraphRankCross.right_regular o).r
  have hu := (Agent31GraphRankCross.right_regular o).u
  rw [Agent52GraphPivot.physical_refR] at hr
  rw [Agent52GraphPivot.physical_refU] at hu
  have hc := gp_coord_at o n (Agent31GraphRankLocal.other_regular o)
  exact regular_ne o (matrix_det (context o) (matrix_add (context o) hr
    (matrix_smul (context o) hc hu))) (by fin_cases o <;> fin_cases n <;> decide)

theorem odd_affine_swap {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (s : Source K) (v : Input K) (l m c d : K) (h : Fin 2) (hne : l≠m) :
    affine (oddAffine s v m l h) d c=affine (oddAffine s v l m h) c d := by
  have h1 : mixLeft s m l=mixRight s l m := by
    funext j
    unfold mixLeft mixRight
    field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring
  have h2 : mixRight s m l=mixLeft s l m := by
    funext j
    unfold mixLeft mixRight
    field_simp [sub_ne_zero.mpr hne,sub_ne_zero.mpr hne.symm] <;> ring
  simp [affine,oddAffine,h1,h2] <;> abel

/-- All five ACTUAL left coefficients vanish on the graph component,
with no supplied graph cross, weighted symmetry, or axis hypothesis. -/
theorem actual_graph_left_zero (o : Fin 2) (h : Fin 2) (k : Fin 5) :
    leftMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h k=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  have op : OpenChart b (diagonalInput b) l m := physical_graph_chart o 0 b.A⁻¹
  apply coefficients_of_six_points b op.graph l m op.distinct _
    (graph_sample_certificate o).2.2 _ k
  intro n
  exact graph_plane_reduced_cross op (gp o n).1 (gp o n).2
    (gp_D_ne o n) (gp_Dt_ne o n) (gp_Lg_ne o n) (gp_phi o n)
    (gm_open o n) (gm_delta o n) (gp_left_unit o n)
    (Agent52GraphPivot.graph_ccd_nonzero o)
    (physical_graph_receiver o) (physical_graph_omega o) h

/-- The same physical points give the right remainder, using the
exact root swap of the odd affine numerator before cubic reduction. -/
theorem actual_graph_right_zero (o : Fin 2) (h : Fin 2) (k : Fin 5) :
    rightMatrix (physicalBase o) (diagonalInput (physicalBase o))
      (graphRoot o) (graphOther o) h k=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  have op : OpenChart b (diagonalInput b) l m := physical_graph_chart o 0 b.A⁻¹
  apply coefficients_of_six_points b op.graph l m op.distinct _
    (graph_sample_certificate o).2.2 _ k
  intro n
  let a := (gp o n).1
  let t := (gp o n).2
  have hc := graph_plane_chart_cubic op a t (gp_D_ne o n) (gp_Dt_ne o n)
    (gp_Lg_ne o n) (gp_phi o n) (gm_open o n)
  have hz := graph_plane_raw_cross op.swapped a t (gp_D_ne o n) (gp_Dt_ne o n)
    (gp_Lg_ne o n) (gp_phi o n) (gm_open o n) (gm_delta o n)
    (gp_right_unit o n) h
  dsimp only at hz hc
  rw [odd_affine_swap _ _ l m _ _ h op.distinct] at hz
  rw [← right_eval op (Agent52GraphPivot.graph_ccd_nonzero o)
    (physical_graph_receiver o) (physical_graph_omega o) h _ _ hc]
  exact hz

/-- Actual fixed-source symmetry numerator: the exact weighted
graph defect is zero because both physical remainder coefficients
are zero, and the root gap and receiver block determinant are units. -/
theorem actual_symmetryNumerator_zero (o : Fin 2) (h g k : Fin 2) (hgk : g≠k) :
    Agent103TwoCrossGraph.symmetryNumerator (physicalBase o) h g k=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  have op : OpenChart b (diagonalInput b) l m := physical_graph_chart o 0 b.A⁻¹
  have heq := Agent101GraphSymmetry.actual_graph_defect_exact o h g k
  dsimp only at heq
  rw [actual_graph_left_zero o h 0,actual_graph_right_zero o h 1] at heq
  have hz : ((l-m)*(block (R b.physical 1) g).det) •
      graphR1 (boundaryData b h g k) (cg b.physical) b.A=0 := by
    rw [← heq]
    simp [CubicBalance.blockAt]
  have hR := ActualMixedCubic.block_det_ne _ (receiver_even b.physical 1 (by decide))
    (physical_graph_receiver o) g
  have hu := mul_ne_zero (sub_ne_zero.mpr op.distinct) hR
  have hW : graphR1 (boundaryData b h g k) (cg b.physical) b.A=0 := by
    ext i j
    have hh := congrArg (fun M : M4 (K:=L o) => M i j) hz
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply] at hh ⊢
    exact (mul_eq_zero.mp hh).resolve_left hu
  exact (Agent103TwoCrossGraph.symmetryNumerator_zero_iff b op.graph
    (donorRefUnit b op.graph.physical op.donor) op.Qunit h g k hgk).mpr hW

/-- Both actual common-polynomial graph evaluations, with all
physical constant graph hypotheses discharged. -/
theorem actual_graph_common_zeros (o : Fin 2) (h g : Fin 2) :
    (actualCommonPoly (physicalBase o) h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphRoot o))=0 ∧
    (actualCommonPoly (physicalBase o) h g (CrossPolynomialOperator.other g)).map
      (Polynomial.evalRingHom (graphOther o))=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  have op : OpenChart b (diagonalInput b) l m := physical_graph_chart o 0 b.A⁻¹
  obtain ⟨hl,hm⟩ := Agent35CrossComplement.actualCommonPoly_both_closed op h g
    (CrossPolynomialOperator.other g) (physical_graph_receiver o)
    (physical_graph_omega o) (Agent101GraphSymmetry.graph_etaDen_ne o)
    (Agent52GraphPivot.graph_ccd_nonzero o)
  rw [actual_graph_left_zero o h 0] at hl
  rw [actual_graph_right_zero o h 1] at hm
  constructor
  · rw [hl]
    simp [CubicBalance.blockAt]
  · rw [hm]
    simp [CubicBalance.blockAt]

/-- All actual graph constant coefficients in the precise 160-column
ordering consumed by the moving-root derivative rank system. -/
theorem actual_graph_vector_zero (o : Fin 2) (h g : Fin 2) :
    ActualGenericCrossRows.actualVector (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h g=0 := by
  have hh : ActualGenericCrossRows.coefficients (physicalBase o)
      (diagonalInput (physicalBase o)) (graphRoot o) (graphOther o) h=0 := by
    funext c k
    fin_cases c
    · simpa only [ActualGenericCrossRows.coefficients,if_pos rfl,Pi.zero_apply]
        using actual_graph_left_zero o h k
    · simpa only [ActualGenericCrossRows.coefficients,
        if_neg (show (1 : Fin 2)≠0 by decide),Pi.zero_apply]
        using actual_graph_right_zero o h k
  rw [ActualGenericCrossRows.actualVector,hh]
  funext j
  simp [ActualGenericCrossRows.pack,CrossProjectorBinding.vec,
    CrossProjectorBinding.offBlock,CrossProjectorBinding.blockAt8]

end
end Brent.Paper2.Nonlinear.Receiving.Agent137GraphCertificate
