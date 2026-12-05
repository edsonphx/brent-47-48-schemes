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
  rw [← slice_change,← stack_halves (Receiving.total RelativeTargetBinding.referenceSource)]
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

theorem vertex_inverse :
    vertex referenceBase*lowerFrame referenceBase=1 := by
  obtain ⟨_,_,hv,hvo,hj,_,_,_,_,_⟩ :=
    RelativeFrameAt.gauge_regular referenceBase reference_marked
  let v := Receiving.gauge referenceBase
  have he := (Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      (RegularAt.matrix_mul ctx hv hj) (by decide))
  have ho := (Matrix.isUnit_iff_isUnit_det _).mp
    (RelativeSpectralCoordinates.det_unit_of_regular ctx
      (RegularAt.matrix_mul ctx hvo hj) (by decide))
  have hE := Receiving.inv_right (v.V*v.J) he.ne_zero
  have hO := Receiving.inv_right (v.Vo*v.J) ho.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vertex,lowerFrame,Receiving.blockdiag,Matrix.mul_apply,
      Fin.sum_univ_succ,Matrix.one_apply] at ⊢ <;>
    first
    | exact congrFun (congrFun hE 0) 0
    | exact congrFun (congrFun hE 0) 1
    | exact congrFun (congrFun hE 1) 0
    | exact congrFun (congrFun hE 1) 1
    | exact congrFun (congrFun hO 0) 0
    | exact congrFun (congrFun hO 0) 1
    | exact congrFun (congrFun hO 1) 0
    | exact congrFun (congrFun hO 1) 1
    | rfl

theorem H_contract :
    flatten (fieldY 3)=sumFirst K*upperTensor referenceBase := by
  let U := upperTensor referenceBase-graphMatrix referenceBase*lowerTensor referenceBase
  let V := lowerGraph referenceBase*lowerTensor referenceBase
  have hw : (sourceW 3).map ctx.emb=
      fun i j => if j.val<4 then sumFirst K i (Fin.ofNat 4 j.val)
        else (sumFirst K*vertex referenceBase*undoLower K) i (Fin.ofNat 4 j.val) := by
    have hS : (sumFirst RelativeSourceSubstitution.Source).map ctx.emb=sumFirst K := by
      ext i j; simp [sumFirst,apply_ite]
    have hU : (undoLower RelativeSourceSubstitution.Source).map ctx.emb=undoLower K := by
      ext i j; simp [undoLower,apply_ite]
    have hL : (sumFirst RelativeSourceSubstitution.Source*liftMat vertex_regular*
        undoLower RelativeSourceSubstitution.Source).map ctx.emb=
        sumFirst K*vertex referenceBase*undoLower K := by
      rw [Matrix.map_mul,Matrix.map_mul,hS,liftMat_emb,hU]
    ext i j
    change ctx.emb (Hframe i j)=_
    unfold Hframe join
    split
    · exact congrFun (congrFun hS i) _
    · exact congrFun (congrFun hL i) _
  have h : flatten (fieldY 3)=(sourceW 3).map ctx.emb*full physicalTotal := by
    ext k j
    simp [flatten,fieldY,RationalAnchor.mode,Matrix.mul_apply,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,full]
  rw [h,hw,physical_flat]
  change _*change (stack U V)=_
  have he : (fun i j => if j.val<4 then sumFirst K i (Fin.ofNat 4 j.val)
        else (sumFirst K*vertex referenceBase*undoLower K) i (Fin.ofNat 4 j.val))*
      change (stack U V)=sumFirst K*U+
        (sumFirst K*vertex referenceBase*undoLower K)*(lowerChange K*V) := by
    ext i j
    fin_cases i <;>
      simp [Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ,
        change_entry,stack,lowerChange] <;> ring
  rw [he]
  have hc : (sumFirst K*vertex referenceBase*undoLower K)*(lowerChange K*V)=
      sumFirst K*(vertex referenceBase*V) := by
    calc
      _ = sumFirst K*(vertex referenceBase*((undoLower K*lowerChange K)*V)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [undo_lower_mul,Matrix.one_mul]
  rw [hc]
  have hv : vertex referenceBase*V=graphMatrix referenceBase*lowerTensor referenceBase := by
    unfold V lowerGraph
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vertex_inverse,Matrix.one_mul]
  rw [hv,← Matrix.mul_add]
  congr 1
  unfold U
  abel

theorem H_pencil (k : Fin 4) :
    fieldY 3 k=if k=0 then OriginalTotal.upper referenceBase.physical 0+
      OriginalTotal.upper referenceBase.physical 1 else
      OriginalTotal.upper referenceBase.physical k := by
  ext i j
  have h := congrFun (congrFun H_contract k) (RelativeFrameAt.entryIndex i j)
  fin_cases k <;> simpa [flatten,upperTensor,sumFirst,Matrix.mul_apply,
    Fin.sum_univ_succ,RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right,
    Matrix.add_apply] using h

/-- The original common source denominator cancels in the normalized
H target. All entries are polynomial identities at the varying point. -/
theorem H_canonical (k : Fin 4) :
    fieldY 3 k=(PhysicalSource.sourceDen referenceBase.physical)⁻¹ •
      Spectral.CanonicalTargets.target referenceBase.A referenceBase.T
        referenceBase.s referenceBase.r 0 k := by
  have h (l : Fin 4) : OriginalTotal.upper referenceBase.physical l=
      (PhysicalSource.sourceDen referenceBase.physical)⁻¹ •
      Spectral.CanonicalTargets.H referenceBase.A referenceBase.T
        referenceBase.s referenceBase.r l := by
    ext i j
    simp [OriginalTotal.upper,PhysicalSource.graded,PhysicalSource.H,
      Spectral.CanonicalTargets.H,Spectral.CanonicalTargets.base,
      PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
      PhysicalSource.sourceDen,PhysicalSource.k,PhysicalSource.flip,
      PhysicalSource.flipT,PhysicalSource.oddSign,PhysicalSource.columnSign,
      Receiving.GraphBase.physical,OriginalTotal.physicalBase,
      Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv] <;>
      split <;> try split <;> ring
  rw [H_pencil]
  by_cases hk : k=0
  · simp [hk,h,Spectral.CanonicalTargets.target,smul_add]
  · simp [hk,h,Spectral.CanonicalTargets.target]


end
end Brent.Paper2.Residual.ActualTargetPencils
