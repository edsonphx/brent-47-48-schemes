import Brent.Paper2.Residual.RelativeSourceSections
import Brent.Paper2.Residual.RelativeActualPair
import Brent.Paper2.Residual.RelativeActualTensor

/-! Physical receiver annihilator. The frame is obtained by undoing
the common-total transport of the principal development contributor, not by choosing
an arbitrary lifting of a kernel at the rational mark. -/
namespace Brent.Paper2.Residual.RelativeMovingFrames
open scoped BigOperators
open MvPowerSeries
open Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx)
open RelativeFrameAt (slices actualFlat)
open RelativeGraphSource (referenceBase movingBase reference_marked moving_marked)
open RelativeReceivingRoot (actualSource actualInput)
open RelativeFrame RelativeTransport
open RelativePivotHull (Hull divisor)
open RelativeSourceSections
open RelativeReferenceLift (dividedMatrix dividedMatrix_spec)
noncomputable section

abbrev M4 (F : Type*) := Matrix (Fin 4) (Fin 4) F
abbrev W4 (F : Type*) := Matrix (Fin 4) (Fin 8) F

def refUnit : (M4 K)ˣ :=
  (lowerGraph_unit_of_regular ctx referenceBase
    (RelativeFrameAt.lowerGraph_regular referenceBase reference_marked)).unit

theorem refUnit_val : (refUnit : M4 K)=lowerGraph referenceBase :=
  (lowerGraph_unit_of_regular ctx referenceBase
    (RelativeFrameAt.lowerGraph_regular referenceBase reference_marked)).unit_spec

def shear : M4 K :=
  (graphMatrix referenceBase-graphMatrix movingBase)*(↑refUnit⁻¹ : M4 K)

def undoLower (F : Type*) [CommRing F] : M4 F :=
  fun i j => (if i=j then 1 else 0)-(if i=2 ∧ j=3 then 3 else 0)

def lowerChange (F : Type*) [CommRing F] : M4 F :=
  fun i j => (if i=j then 1 else 0)+(if i=2 ∧ j=3 then 3 else 0)

theorem undo_lower_mul (F : Type*) [CommRing F] :
    undoLower F*lowerChange F=1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [undoLower,lowerChange,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.one_apply]

def unmix : W4 K :=
  fun i j => if j.val<4 then (if i.val=j.val then 1 else 0)
    else (shear*undoLower K) i (Fin.ofNat 4 j.val)

/-- Applying the moving four-row frame to the changed flattening
exactly undoes its upper-right correction. -/
theorem unmix_change (U V : RelativeFrame.Slice (K:=K)) :
    unmix*change (stack U V)=U+shear*V := by
  have hlow : (fun (i : Fin 4) (j : Fin 64) =>
      change (stack U V) (hi i) j)=lowerChange K*V := by
    ext i j
    fin_cases i <;>
      simp [change_entry,hi,stack,lowerChange,Matrix.mul_apply,Fin.sum_univ_succ]
  have hup : (fun (i : Fin 4) (j : Fin 64) =>
      change (stack U V) (lo i) j)=U := by
    ext i j
    fin_cases i <;> simp [change_entry,lo,stack]
  have he : unmix*change (stack U V)=U+(shear*undoLower K)*(lowerChange K*V) := by
    ext i j
    have h₁ := congrFun (congrFun hup i) j
    have h₂ := fun k => congrFun (congrFun hlow k) j
    fin_cases i <;>
      simp [unmix,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ,
        lo,hi] at h₁ h₂ ⊢ <;>
      simp only [← h₂] <;> rw [← h₁] <;> ring
  rw [he]
  congr 1
  calc
    _ = shear*((undoLower K*lowerChange K)*V) := by noncomm_ring
    _ = _ := by rw [undo_lower_mul,one_mul]

/-- This identity is in the actual nine-dimensional fraction field,
before any substitution into the relative pivot hull. -/
theorem annihilate : unmix*actualFlat 0=0 := by
  let Z := lower (Receiving.aggregate actualSource actualInput 0)
  change unmix*change (stack
    (top (graphMatrix referenceBase) (graphMatrix movingBase)
      RelativeFrameAt.movingUnit (upper (Receiving.aggregate actualSource actualInput 0)) Z)
    (bottom (lowerGraph referenceBase) RelativeFrameAt.movingUnit Z))=0
  rw [receiver_upper_zero,unmix_change]
  unfold top bottom upperRight lowerRight shear
  rw [zero_add,← refUnit_val]
  have h :
      ((graphMatrix referenceBase-graphMatrix movingBase)*(↑refUnit⁻¹ : M4 K))*
        ((↑refUnit : M4 K)*(↑RelativeFrameAt.movingUnit⁻¹ : M4 K)*Z)=
      (graphMatrix referenceBase-graphMatrix movingBase)*
        (↑RelativeFrameAt.movingUnit⁻¹ : M4 K)*Z := by
    calc
      _ = (graphMatrix referenceBase-graphMatrix movingBase)*
        (((↑refUnit⁻¹ : M4 K)*(↑refUnit : M4 K))*
          ((↑RelativeFrameAt.movingUnit⁻¹ : M4 K)*Z)) := by noncomm_ring
      _ = _ := by rw [Units.inv_mul,one_mul,Matrix.mul_assoc]
  rw [h,sub_mul,sub_mul,sub_mul,sub_mul]
  abel

theorem refInverse_regular :
    MatAt ctx (↑refUnit⁻¹ : M4 K) (↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat) := by
  have h : Receiving.inv (lowerGraph referenceBase)=(↑refUnit⁻¹ : M4 K) := by
    apply Receiving.inv_of_left
    rw [← refUnit_val,Units.inv_mul]
  have h₀ : Receiving.inv (lowerGraph Receiving.anchorBase)=
      (↑RelativeFrameAt.anchorUnit⁻¹ : M4 Rat) := by
    apply Receiving.inv_of_left
    rw [← RelativeFrameAt.anchorUnit_val,Units.inv_mul]
  rw [← h,← h₀]
  exact matrix_inv ctx (RelativeFrameAt.lowerGraph_regular referenceBase reference_marked)
    lowerGraph_anchor_nonzero

def upperSelect (F : Type*) [CommRing F] : W4 F :=
  fun i j => if i.val=j.val then 1 else 0

theorem unmix_regular : MatAt ctx unmix (upperSelect Rat) := by
  have hs : MatAt ctx shear (0 : M4 Rat) := by
    unfold shear
    simpa using matrix_mul ctx (matrix_sub ctx
      (RelativeFrameAt.graphMatrix_regular referenceBase reference_marked)
      (RelativeFrameAt.graphMatrix_regular movingBase moving_marked)) refInverse_regular
  have hu : MatAt ctx (undoLower K) (undoLower Rat) := by
    intro i j
    unfold undoLower
    split <;> split <;>
      first | exact RegularAt.sub ctx (one ctx) (nat ctx 3)
            | exact RegularAt.sub ctx (one ctx) (zero ctx)
            | exact RegularAt.sub ctx (zero ctx) (nat ctx 3)
            | exact RegularAt.sub ctx (zero ctx) (zero ctx)
  have hsu : MatAt ctx (shear*undoLower K) (0 : M4 Rat) := by
    simpa using matrix_mul ctx hs hu
  intro i j
  unfold unmix upperSelect
  by_cases hj : j.val<4
  · rw [if_pos hj]
    split <;> first | exact one ctx | exact zero ctx
  · rw [if_neg hj,if_neg (by omega)]
    exact hsu _ _

/-- The lifted source frame carries all of its rational-function
identities because the lift is through an injective field map. -/
def sourceFrame : W4 Source :=
  fun i j => RegularAt.lift ctx (unmix_regular i j)

theorem sourceFrame_emb : sourceFrame.map ctx.emb=unmix := by
  ext i j
  exact RegularAt.lift_emb ctx (unmix_regular i j)

theorem sourceFrame_mark : sourceFrame.map constantCoeff=upperSelect Rat := by
  ext i j
  exact RegularAt.lift_mark ctx (unmix_regular i j)

def sourceReceiver (P : RelativeCenteredPair.RegularPair ctx) :
    RelativeTransport.Full (R:=Source) :=
  full (fun k => (RelativePairChart.pair C RelativeAugmentedChart.x 0 k).map
    (RelativeSourceSubstitution.hom P))

theorem sourceReceiver_emb (P : RelativeCenteredPair.RegularPair ctx)
    (hP : P.T=RelativeFrameAt.slices) :
    (sourceReceiver P).map ctx.emb=actualFlat 0 := by
  rw [← RelativeFrameAt.slices_flat]
  ext i j
  have h := RelativeSourceSubstitution.pair_physical P 0 i
  rw [hP] at h
  exact congrFun (congrFun h _) _

theorem source_annihilate (P : RelativeCenteredPair.RegularPair ctx)
    (hP : P.T=RelativeFrameAt.slices) :
    sourceFrame*sourceReceiver P=0 := by
  apply Spectral.TargetSpanDescent.injective_matrix ctx.emb ctx.inj
  rw [Matrix.map_mul,sourceFrame_emb,sourceReceiver_emb P hP,Matrix.map_zero]
  exact annihilate

def physicalFrame (s : RelativeDivisor.CompatibleSource) (i : Fin 2) : W4 Hull :=
  sourceFrame.map (graphSection s i)

theorem frame_mark (s : RelativeDivisor.CompatibleSource) (i : Fin 2) :
    (physicalFrame s i).map constantCoeff=upperSelect Rat := by
  ext k j
  change constantCoeff (sectionMap s (velocity i) (sourceFrame k j))=_
  rw [section_mark]
  exact congrFun (congrFun sourceFrame_mark k) j

def physicalReceiver : RelativeTransport.Full (R:=Hull) :=
  full (RelativeActualTensor.pair 0)

theorem physical_divisor (P : RelativeCenteredPair.RegularPair ctx)
    (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P) (i : Fin 2) :
    physicalReceiver.map divisor=
      ((sourceReceiver P).map (graphSection s i)).map divisor := by
  ext k j
  let p := RelativePairChart.pair C RelativeAugmentedChart.x 0 k
    (Fin.ofNat 8 (j.val/8)) (Fin.ofNat 8 j.val)
  change divisor (RelativeTarget.solution p)=
    divisor (sectionMap s (velocity i) (RelativeSourceSubstitution.hom P p))
  rw [← section_pullback s (velocity i) p,hs]
  rfl

theorem annihilate_divisor (P : RelativeCenteredPair.RegularPair ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P) (i : Fin 2) :
    (physicalFrame s i*physicalReceiver).map divisor=0 := by
  rw [Matrix.map_mul,physical_divisor P s hs i,physicalFrame,
    ← Matrix.map_mul,← Matrix.map_mul,source_annihilate P hP]
  simp

/-- The two full moving receiver references are divided by the same
transverse parameter. This is divisibility of series, not jets. -/
def regularReference (P : RelativeCenteredPair.RegularPair ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P) (i : Fin 2) :
    RelativeTransport.Half (R:=Hull) :=
  dividedMatrix (physicalFrame s i*physicalReceiver)
    (annihilate_divisor P hP s hs i)

theorem regularReference_binding (P : RelativeCenteredPair.RegularPair ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P) (i : Fin 2) :
    physicalFrame s i*physicalReceiver=
      RelativeParameter.parameter • regularReference P hP s hs i :=
  dividedMatrix_spec _ _

end
end Brent.Paper2.Residual.RelativeMovingFrames
