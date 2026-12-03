import Brent.Paper2.Residual.RelativeAlternateReferences
import Brent.Paper2.Residual.RelativeTargetBinding
import Brent.Paper2.Residual.RelativeSourceJets

/-! The nine physical row frames. Groups 1,2 are the two lifts
of the actual moving graph; group 3 undoes the reference vertex
and adds the graph shift; group 4 uses the reflected vertex.
The other five frames are the fixed rows in the actual certificate. -/
namespace Brent.Paper2.Residual.ActualGroupFrames
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativePivotHull (Hull divisor)
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (referenceBase reference_marked)
open RelativeSourceSections (graphSection)
open RelativeMovingFrames (physicalFrame undoLower upperSelect)
open RationalAnchor (I)
noncomputable section

abbrev M4 (R : Type*) := Matrix (Fin 4) (Fin 4) R
abbrev W4 (R : Type*) := Matrix (Fin 4) I R

def sumFirst (R : Type*) [CommRing R] : M4 R :=
  fun i j => (if i=j then 1 else 0)+(if i=0 ∧ j=1 then 1 else 0)

def vertex (p : Receiving.GraphBase K) : M4 K :=
  Receiving.blockdiag ((Receiving.gauge p).V*(Receiving.gauge p).J)
    ((Receiving.gauge p).Vo*(Receiving.gauge p).J)

def vertexMark : M4 Rat :=
  Receiving.blockdiag ((Receiving.gauge Receiving.anchorBase).V*(Receiving.gauge Receiving.anchorBase).J)
    ((Receiving.gauge Receiving.anchorBase).Vo*(Receiving.gauge Receiving.anchorBase).J)

theorem vertex_regular : MatAt ctx (vertex referenceBase) vertexMark := by
  obtain ⟨_,_,hv,hvo,hj,_,_,_,_,_⟩ :=
    RelativeFrameAt.gauge_regular referenceBase reference_marked
  exact RelativeFrameAt.blockdiag_regular (matrix_mul ctx hv hj) (matrix_mul ctx hvo hj)

def reflectedVertex (p : Receiving.GraphBase K) : M4 K :=
  Receiving.blockdiag (Receiving.gauge p).J (Receiving.gauge p).J

def reflectedMark : M4 Rat :=
  Receiving.blockdiag (Receiving.gauge Receiving.anchorBase).J
    (Receiving.gauge Receiving.anchorBase).J

theorem reflected_regular : MatAt ctx (reflectedVertex referenceBase) reflectedMark := by
  obtain ⟨_,_,_,_,hj,_,_,_,_,_⟩ :=
    RelativeFrameAt.gauge_regular referenceBase reference_marked
  exact RelativeFrameAt.blockdiag_regular hj hj

def liftMat {m n : Type*} {A : Matrix m n K} {B : Matrix m n Rat}
    (h : MatAt ctx A B) : Matrix m n Source :=
  fun i j => RegularAt.lift ctx (h i j)

theorem liftMat_emb {m n : Type*} {A : Matrix m n K} {B : Matrix m n Rat}
    (h : MatAt ctx A B) : (liftMat h).map ctx.emb=A := by
  ext i j; exact RegularAt.lift_emb ctx (h i j)

theorem liftMat_mark {m n : Type*} {A : Matrix m n K} {B : Matrix m n Rat}
    (h : MatAt ctx A B) : (liftMat h).map constantCoeff=B := by
  ext i j; exact RegularAt.lift_mark ctx (h i j)

def join (L R : M4 Source) : W4 Source :=
  fun i j => if j.val<4 then L i (Fin.ofNat 4 j.val) else R i (Fin.ofNat 4 j.val)

def Hframe : W4 Source :=
  join (sumFirst Source) (sumFirst Source*liftMat vertex_regular*undoLower Source)

def reflectedFrame : W4 Source :=
  join 1 (liftMat reflected_regular*undoLower Source)

def joinRat (L R : M4 Rat) : W4 Rat :=
  fun i j => if j.val<4 then L i (Fin.ofNat 4 j.val) else R i (Fin.ofNat 4 j.val)

theorem Hframe_mark : Hframe.map constantCoeff=
    joinRat (sumFirst Rat) (sumFirst Rat*vertexMark*undoLower Rat) := by
  have hL : (sumFirst Source).map constantCoeff=sumFirst Rat := by
    ext i j; simp [sumFirst,apply_ite]
  have hR : (undoLower Source).map constantCoeff=undoLower Rat := by
    ext i j; simp [undoLower,apply_ite]
  have hm : (sumFirst Source*liftMat vertex_regular*undoLower Source).map constantCoeff=
      sumFirst Rat*vertexMark*undoLower Rat := by
    rw [Matrix.map_mul,Matrix.map_mul,hL,liftMat_mark,hR]
  ext i j
  unfold Hframe join joinRat
  split <;> first | exact congrFun (congrFun hL i) _ | exact congrFun (congrFun hm i) _

theorem reflectedFrame_mark : reflectedFrame.map constantCoeff=
    joinRat 1 (reflectedMark*undoLower Rat) := by
  have hR : (undoLower Source).map constantCoeff=undoLower Rat := by
    ext i j; simp [undoLower,apply_ite]
  have hm : (liftMat reflected_regular*undoLower Source).map constantCoeff=
      reflectedMark*undoLower Rat := by
    rw [Matrix.map_mul,liftMat_mark,hR]
  ext i j
  unfold reflectedFrame join joinRat
  split
  · simp [Matrix.one_apply,apply_ite]
  · exact congrFun (congrFun hm i) _

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem Hframe_anchor :
    joinRat (sumFirst Rat) (sumFirst Rat*vertexMark*undoLower Rat)=
      RationalAnchor.W 3 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem reflectedFrame_anchor :
    joinRat 1 (reflectedMark*undoLower Rat)=RationalAnchor.W 4 := by decide +kernel

def fixed (g : Fin 9) : W4 Hull := (Matrix.of (RationalAnchor.W g)).map C

def W (s : RelativeDivisor.CompatibleSource) (g : Fin 9) : W4 Hull :=
  if g=1 then physicalFrame s 0
  else if g=2 then physicalFrame s 1
  else if g=3 then Hframe.map (graphSection s 0)
  else if g=4 then reflectedFrame.map (graphSection s 0)
  else fixed g

theorem map_section_mark (s : RelativeDivisor.CompatibleSource) (i : Fin 2)
    (A : W4 Source) : (A.map (graphSection s i)).map constantCoeff=A.map constantCoeff := by
  ext k j
  exact RelativeSourceSections.section_mark s _ _

theorem W_mark (s : RelativeDivisor.CompatibleSource) (g : Fin 9) :
    (W s g).map constantCoeff=RationalAnchor.W g := by
  fin_cases g
  · simp [W,fixed,Matrix.of_apply]
  · simpa [W] using RelativeMovingFrames.frame_mark s 0
  · simpa [W] using RelativeMovingFrames.frame_mark s 1
  · simp [W,map_section_mark,Hframe_mark,Hframe_anchor]
  · simp [W,map_section_mark,reflectedFrame_mark,reflectedFrame_anchor]
  all_goals simp [W,fixed,Matrix.of_apply]

theorem W_moving (s : RelativeDivisor.CompatibleSource) (i : Fin 2) :
    W s (if i=0 then 1 else 2)=physicalFrame s i := by
  fin_cases i <;> simp [W]

theorem W_alternate (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (hg : RationalAnchor.mode g=1 ∨ RationalAnchor.mode g=2) :
    W s g=RelativeAlternateReferences.frame g := by
  fin_cases g <;> simp [RationalAnchor.mode] at hg <;>
    rfl

end
end Brent.Paper2.Residual.ActualGroupFrames
