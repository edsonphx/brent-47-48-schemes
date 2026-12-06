import Brent.Paper2.Spectral.IntertwinerDimension
import Brent.Paper2.Spectral.InvariantProjectors

/-! Trace binding for the actual marked joint projector decomposition.
The upper block is the restriction to the marked graph; the lower
block is the induced operator on the quotient. Trace additivity gives
their two-plus-two multiplicities without constructing eigenvectors. -/
namespace Brent.Paper2.Spectral.MarkedProjectorTrace
open scoped BigOperators
open GraphTransport JointProjectors InvariantProjectors
open MarkedJointOperators MarkedGraphSplit
variable {K : Type*} [Field K] [CharZero K] [Algebra Rat K]

abbrev A8 (K : Type*) := Matrix (Fin 8) (Fin 8) K
abbrev B8 (K : Type*) := B (A:=A8 K)

theorem scalar_eq (x : K) :
    scalar x=(x • (1 : B8 K)) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [scalar,diag,block,Matrix.one_apply,Matrix.smul_apply]

theorem top_add (P Q : B8 K) (t : A8 K) :
    top (P+Q) t=top P t+top Q t := by
  simp only [top,Matrix.add_apply,add_mul]
  abel

theorem top_smul (c : K) (P : B8 K) (t : A8 K) :
    top (c • P) t=c • top P t := by
  simp [top,Matrix.smul_apply,Matrix.smul_mul,smul_add]

theorem top_one (t : A8 K) : top (1 : B8 K) t=1 := by
  simp [top,Matrix.one_apply]

theorem top_mul (P Q : B8 K) (t : A8 K) (hq : invariant Q t) :
    top (P*Q) t=top P t*top Q t := by
  have hq' : Q 1 0+Q 1 1*t=t*(Q 0 0+Q 0 1*t) := hq
  rw [← block_eta P,← block_eta Q]
  simp only [block_mul,top,block,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.head_cons,Matrix.head_fin_const]
  calc
    _ = P 0 0*(Q 0 0+Q 0 1*t)+P 0 1*(Q 1 0+Q 1 1*t) := by noncomm_ring
    _ = _ := by rw [hq']; noncomm_ring

theorem blockTrace_add (P Q : B8 K) :
    blockTrace (P+Q)=blockTrace P+blockTrace Q := by
  simp only [blockTrace,Matrix.add_apply,Matrix.trace_add]
  abel

theorem blockTrace_smul (c : K) (P : B8 K) :
    blockTrace (c • P)=c*blockTrace P := by
  simp [blockTrace,Matrix.smul_apply,Matrix.trace_smul,mul_add]

theorem blockTrace_one : blockTrace (1 : B8 K)=16 := by
  simp [blockTrace,Matrix.one_apply,Matrix.trace]
  norm_num

theorem top_S (g : Fin 9) (e : K) :
    top (S g e) (ActualGraphAnchor.T g e)=
      ActualGraphAnchor.graphSRestriction g e := by
  rw [S_shape]
  simp [top,block,ActualGraphAnchor.graphSRestriction,Matrix.smul_mul]

theorem top_J (g : Fin 9) (e : K) :
    top (J g e) (ActualGraphAnchor.T g e)=
      ActualGraphAnchor.graphJRestriction g e := by
  rw [J_shape]
  simp [top,block,ActualGraphAnchor.graphJRestriction]

theorem side_formula (P : B8 K) (i : Bool) :
    side (positive (scalar (1/2 : K)) P) i=
      (1/2 : K) • ((1 : B8 K)+JointGraphCoordinates.sign i • P) := by
  rw [positive,scalar_eq,Matrix.smul_mul,one_mul]
  cases i
  · simp only [side,Bool.false_eq_true,if_false,JointGraphCoordinates.sign]
    have h : (1/2 : K)+(1/2 : K)=1 := by norm_num
    calc
      _ = ((1/2 : K)+(1/2 : K)) • (1 : B8 K)-
        (1/2 : K) • ((1 : B8 K)+P) := by rw [h,one_smul]
      _ = _ := by simp only [add_smul,smul_add,neg_one_smul,smul_neg]; abel
  · simp [side,JointGraphCoordinates.sign]

theorem marked_formula (g : Fin 9) (e l m : K) (i : Label) :
    markedP g e l m i =
      (1/4 : K) • ((1 : B8 K)+
        (JointGraphCoordinates.sign i.1*l⁻¹) • S g e+
        (JointGraphCoordinates.sign i.2*m⁻¹) • J g e+
        (JointGraphCoordinates.sign i.1*l⁻¹*
          (JointGraphCoordinates.sign i.2*m⁻¹)) • (S g e*J g e)) := by
  unfold markedP JointProjectors.P
  rw [side_formula,side_formula]
  simp only [normalizedS,normalizedJ,scalar_eq,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,smul_smul]
  rw [show (1/2 : K)*(1/2)=1/4 by norm_num]
  congr 1
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,smul_smul,one_mul,mul_one]
  abel

theorem ambient_four (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g)) (i : Label) :
    blockTrace (markedP g e l m i)=4 := by
  obtain ⟨hs,hj,hp⟩ := ambient_traces g e he
  rw [marked_formula,blockTrace_smul]
  simp only [blockTrace_add,blockTrace_smul,blockTrace_one,hs,hj,hp,
    mul_zero,add_zero]
  norm_num

theorem restriction_two (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g)) (i : Label) :
    (top (markedP g e l m i) (ActualGraphAnchor.T g e)).trace=2 := by
  obtain ⟨hs,hj,hp⟩ := ActualGraphAnchor.restriction_traces g e he
  have hJ := (marked_invariant g e he).2
  have hI : (1 : A8 K).trace=8 := by simp [Matrix.trace]
  rw [marked_formula]
  simp only [top_smul,top_add,top_one,top_mul _ _ _ hJ,top_S,top_J,
    Matrix.trace_smul,Matrix.trace_add,hI,hs,hj,hp,mul_zero,add_zero]
  norm_num

theorem trace_split (P : B8 K) (t : A8 K) :
    (top P t).trace+(P 1 1-t*P 0 1).trace=blockTrace P := by
  unfold top blockTrace
  rw [Matrix.trace_add,Matrix.trace_sub,Matrix.trace_mul_comm (P 0 1) t]
  abel

theorem complementary_two (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g)) (i : Label) :
    (lower (markedP g e l m) (ActualGraphAnchor.T g e) i).trace=2 := by
  have h := trace_split (markedP g e l m i) (ActualGraphAnchor.T g e)
  rw [restriction_two g e l m he i,ambient_four g e l m he i] at h
  change (markedP g e l m i 1 1-
    ActualGraphAnchor.T g e*markedP g e l m i 0 1).trace=2
  linear_combination h

/-- The actual marked intertwiner space has dimension sixteen for
each of the nine groups in any field containing the required roots. -/
theorem actual_dimension (g : Fin 9) (e l m : K)
    (he : e*e= -algebraMap Rat K (Residual.RationalAnchor.eta g))
    (hl : l*l=algebraMap Rat K (lambdaSq g))
    (hm : m*m=algebraMap Rat K (muSq g)) :
    Module.finrank K (LinearMap.range
      (IntertwinerDimension.coefficient
        (upper (markedP g e l m) (ActualGraphAnchor.T g e))
        (lower (markedP g e l m) (ActualGraphAnchor.T g e))).mulVecLin)=16 := by
  obtain ⟨ho,hc,hi⟩ := marked_projectors g e l m he hl hm
  obtain ⟨ha,hd⟩ := diagonal_orthogonal _ _ ho hi
  obtain ⟨_,hD⟩ := diagonal_complete _ _ hc hi
  apply IntertwinerDimension.range_dimension _ _ ha hd hD
  · intro i
    exact ⟨restriction_two g e l m he i,complementary_two g e l m he i⟩
  · decide

end Brent.Paper2.Spectral.MarkedProjectorTrace
