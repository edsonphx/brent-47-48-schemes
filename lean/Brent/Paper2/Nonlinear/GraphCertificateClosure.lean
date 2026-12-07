import Brent.Paper2.Nonlinear.GraphCertificateMovedRegular
import Brent.Paper2.Nonlinear.GraphSampleRankRegularity
import Brent.Paper2.Nonlinear.GraphAnchorFinalChord
import Brent.Paper2.Nonlinear.GraphSampleRankCoordinates
import Brent.Paper2.Nonlinear.GraphSecantCurveMembership
import Brent.Paper2.Nonlinear.GraphSymmetryDefect
import Brent.Paper2.Nonlinear.GraphPivot

/-! development contributor: the explicit C161 chord points are all regular on the
actual ordered graph component. The cross polynomial vanishes by
exact characteristic-zero interpolation. The modular tests are
strictly unit and rank certificates. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate
open scoped BigOperators
open PhysicalSource CubicBalance ActualCrossReduction ActualDonorCancellation
open GraphAxisCertificate ActualNumerators ModularRegularAt
open CrossComplement GraphRemainder GraphAxis
open RankSource (anchor E)
open RankGraph (graphRoot graphOther)
open GraphRankLocal (L context regular_ne)
open GraphRankPhysical (physicalBase)
open FirstJetPath (diagonalInput)
open PhysicalReference (refR refU refJ0 refJ1)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by norm_num⟩
local instance (o : Fin 2) : DecidableEq (L o) := Classical.decEq _
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem originalAt (o : Fin 2) :
    MovedRegular.SourceAt (context o) (physicalBase o) (MovedRegular.markedBase 0) :=
  ⟨GraphRankCross.transport_at o (RankPhysical.A_regular o),
   GraphRankCross.transport_at o (RankPhysical.T_regular o),
   GraphRankCross.transport_at o (RankPhysical.s_regular o),
   GraphRankCross.transport_at o (RankPhysical.r_regular o),
   GraphRankCross.transport_at o (RankPhysical.z_regular o),
   GraphRankCross.transport_at o (RankPhysical.y_regular o)⟩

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
  have hs : ∀ i : Fin 6, PointAt (context o) (samples z h d i) (samples z0 h0 d0 i) :=
    samples_at_of_residue_rank (context o) hz hh hd
      original_anchor_sample_det_ne original_anchor_final_chord_ne
  refine ⟨hs,?_,?_⟩
  · intro i
    exact samples_onCurve z h d i
  · exact sampleMatrix_det_ne_of_regular (context o) hs original_anchor_sample_det_ne

theorem gp_at (o : Fin 2) (n : Fin 6) : PointAt (context o) (gp o n) (gp0 n) :=
  (graph_sample_certificate o).1 n

theorem gp_phi (o : Fin 2) (n : Fin 6) :
    planePhi (physicalBase o) (gp o n).1 (gp o n).2=0 :=
  samples_onCurve (physicalBase o).z (gauge (physicalBase o)).h
    (gauge (physicalBase o)).d n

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
  by_cases hn : n=2
  · subst n
    let b := physicalBase o
    have op : OpenChart b (diagonalInput b) (graphRoot o) (graphOther o) :=
      GraphAxis.physical_graph_chart o 0 b.A⁻¹
    exact central_reference_det_ne_of_rank b (graph_sample_certificate o).2.2
      (graphRoot o) _ _ op.refL
  · have hr := (GraphRankCross.left_regular o).r
    have hu := (GraphRankCross.left_regular o).u
    rw [GraphPivot.physical_refR] at hr
    rw [GraphPivot.physical_refU] at hu
    have hc := gp_coord_at o n (GraphRankLocal.root_regular o)
    exact regular_ne o (matrix_det (context o) (matrix_add (context o) hr
      (matrix_smul (context o) hc hu))) (by
        fin_cases o <;> fin_cases n <;>
          first | exact False.elim (hn rfl) | decide)

theorem gp_right_unit (o : Fin 2) (n : Fin 6) :
    (refR (physicalBase o) (graphOther o)+
      coord (physicalBase o) (graphOther o) (gp o n).1 (gp o n).2 •
        refU (physicalBase o) (graphOther o)).det≠0 := by
  by_cases hn : n=2
  · subst n
    let b := physicalBase o
    have op : OpenChart b (diagonalInput b) (graphRoot o) (graphOther o) :=
      GraphAxis.physical_graph_chart o 0 b.A⁻¹
    exact central_reference_det_ne_of_rank b (graph_sample_certificate o).2.2
      (graphOther o) _ _ op.refR
  · have hr := (GraphRankCross.right_regular o).r
    have hu := (GraphRankCross.right_regular o).u
    rw [GraphPivot.physical_refR] at hr
    rw [GraphPivot.physical_refU] at hu
    have hc := gp_coord_at o n (GraphRankLocal.other_regular o)
    exact regular_ne o (matrix_det (context o) (matrix_add (context o) hr
      (matrix_smul (context o) hc hu))) (by
        fin_cases o <;> fin_cases n <;>
          first | exact False.elim (hn rfl) | decide)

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
  apply coefficients_of_five_points b op.graph l m op.distinct _
    (graph_sample_certificate o).2.2 _ k
  intro n _
  exact graph_plane_reduced_cross op (gp o n).1 (gp o n).2
    (gp_D_ne o n) (gp_Dt_ne o n) (gp_Lg_ne o n) (gp_phi o n)
    (gm_open o n) (gm_delta o n) (gp_left_unit o n)
    (GraphPivot.graph_ccd_nonzero o)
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
  apply coefficients_of_five_points b op.graph l m op.distinct _
    (graph_sample_certificate o).2.2 _ k
  intro n _
  let a := (gp o n).1
  let t := (gp o n).2
  have hc := graph_plane_chart_cubic op a t (gp_D_ne o n) (gp_Dt_ne o n)
    (gp_Lg_ne o n) (gp_phi o n) (gm_open o n)
  have hz := graph_plane_raw_cross op.swapped a t (gp_D_ne o n) (gp_Dt_ne o n)
    (gp_Lg_ne o n) (gp_phi o n) (gm_open o n) (gm_delta o n)
    (gp_right_unit o n) h
  dsimp only at hz hc
  rw [odd_affine_swap _ _ l m _ _ h op.distinct] at hz
  rw [← right_eval op (GraphPivot.graph_ccd_nonzero o)
    (physical_graph_receiver o) (physical_graph_omega o) h _ _ hc]
  exact hz

/-- Actual fixed-source symmetry numerator: the exact weighted
graph defect is zero because both physical remainder coefficients
are zero, and the root gap and receiver block determinant are units. -/
theorem actual_symmetryNumerator_zero (o : Fin 2) (h g k : Fin 2) (hgk : g≠k) :
    TwoCrossGraph.symmetryNumerator (physicalBase o) h g k=0 := by
  let b := physicalBase o
  let l := graphRoot o
  let m := graphOther o
  have op : OpenChart b (diagonalInput b) l m := physical_graph_chart o 0 b.A⁻¹
  have heq := GraphSymmetryIdentities.actual_graph_defect_exact o h g k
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
  exact (TwoCrossGraph.symmetryNumerator_zero_iff b op.graph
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
  obtain ⟨hl,hm⟩ := CrossComplement.actualCommonPoly_both_closed op h g
    (CrossPolynomialOperator.other g) (physical_graph_receiver o)
    (physical_graph_omega o) (GraphSymmetryIdentities.graph_etaDen_ne o)
    (GraphPivot.graph_ccd_nonzero o)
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
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate
