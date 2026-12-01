import Brent.Paper2.Residual.ActualTargetBinding
import Brent.Paper2.Spectral.CanonicalTargetIdentities
import Brent.Paper2.Spectral.LowerCanonicalTarget

/-! Exact first-mode pencil bindings.  In particular the two moving
targets are the actual donor pencil at the moving graph, not the
donor pencil evaluated at the marked point. -/
namespace Brent.Paper2.Residual.ActualTargetPencils
open scoped BigOperators
open Nonlinear RelativeFrame RelativeTransport
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource
open ActualTargetBinding
open ActualGroupFrames
open RelativeMovingFrames (unmix shear refUnit refUnit_val undoLower lowerChange undo_lower_mul)
noncomputable section

theorem physical_flat :
    full physicalTotal=change (stack
      (upperTensor referenceBase-graphMatrix referenceBase*lowerTensor referenceBase)
      (lowerGraph referenceBase*lowerTensor referenceBase)) := by
  unfold physicalTotal
  rw [← slice_change,← stack_halves]
  rw [upper_total _ reference_shift,lower_total _ reference_shift]
  rfl

theorem moving_contract (g : Fin 9) (hg : g=1 ∨ g=2) :
    flatten (fieldY g)=unmix*full physicalTotal := by
  have hw : (sourceW g).map ctx.emb=unmix := by
    rw [sourceW,if_pos hg,RelativeMovingFrames.sourceFrame_emb]
  have hm : RationalAnchor.mode g=0 := by rcases hg with rfl|rfl <;> decide
  ext k j
  simp only [flatten,fieldY,hm,if_true,Matrix.mul_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,full]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Matrix.map_apply,hw]

theorem moving_flat (g : Fin 9) (hg : g=1 ∨ g=2) :
    flatten (fieldY g)=upperTensor movingBase-
      graphMatrix movingBase*lowerTensor movingBase := by
  rw [moving_contract g hg,physical_flat,RelativeMovingFrames.unmix_change]
  have hc : shear*(lowerGraph referenceBase*lowerTensor referenceBase)=
      (graphMatrix referenceBase-graphMatrix movingBase)*lowerTensor referenceBase := by
    unfold shear
    rw [← refUnit_val]
    calc
      _ = (graphMatrix referenceBase-graphMatrix movingBase)*
        (((↑refUnit⁻¹ : Matrix (Fin 4) (Fin 4) K)*(refUnit : Matrix (Fin 4) (Fin 4) K))*
        lowerTensor referenceBase) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [Units.inv_mul,Matrix.one_mul]
  rw [hc,sub_mul]
  have hu : upperTensor referenceBase=upperTensor movingBase :=
    upper_independent _ _ _ _ _ _ _ _
  have hl : lowerTensor referenceBase=lowerTensor movingBase :=
    lower_independent _ _ rfl rfl same_modulus
  rw [← hu,← hl]
  abel

/-- The normalized target of each moving group is based on the
physical donor itself at the moving point. -/
theorem moving_pencil (g : Fin 9) (hg : g=1 ∨ g=2) (k : Fin 4) :
    fieldY g k=PhysicalSource.D movingBase.physical k := by
  let s : Receiving.Source K := RelativeReceivingRoot.actualSource
  have hb : s.base=movingBase := rfl
  have h := upper_total s (by simpa only [hb] using moving_shift)
  rw [hb] at h
  -- Use the flattening equality at each of its 64 actual columns.
  ext i j
  have he := congrFun (congrFun (moving_flat g hg) k)
    (RelativeFrameAt.entryIndex i j)
  rw [← h] at he
  simpa [flatten,upper,full,lo,Receiving.total,RelativeFrameAt.entryIndex_left,
    RelativeFrameAt.entryIndex_right,hb,Fin.ofNat,Nat.mod_eq_of_lt k.isLt] using he

theorem lower_contract :
    flatten (fieldY 0)=lowerChange K*(lowerGraph referenceBase*lowerTensor referenceBase) := by
  have hw : ∀ k i, ctx.emb (sourceW 0 k i)=
      (if i.val=k.val+4 then 1 else 0 : K) := by
    intro k i
    simp [sourceW,RationalAnchor.W,Matrix.of_apply,MvPowerSeries.C]
  have h : flatten (fieldY 0)=
      fun k j => full physicalTotal (hi k) j := by
    ext k j
    fin_cases k <;> simp [flatten,fieldY,RationalAnchor.mode,hw,full,hi,
      Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fin.sum_univ_succ]
  rw [h,physical_flat]
  ext k j
  fin_cases k <;> simp [change_entry,hi,stack,lowerChange,Matrix.mul_apply,Fin.sum_univ_succ]

/-- All four lower slices are mixed by the one actual lower graph
frame. This exact identity permits the canonical lower word span to
be rebased rather than recomputed on individual formal jets. -/
theorem lower_pencil (k : Fin 4) :
    fieldY 0 k=OriginalTotal.mix (lowerChange K*lowerGraph referenceBase)
      (OriginalTotal.lower referenceBase.A referenceBase.T referenceBase.c) k := by
  have h := lower_contract
  rw [← Matrix.mul_assoc,← flatten_mix] at h
  ext i j
  have he := congrFun (congrFun h k) (RelativeFrameAt.entryIndex i j)
  simpa [flatten,RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right] using he

end
end Brent.Paper2.Residual.ActualTargetPencils
