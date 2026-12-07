import Brent.Paper2.Geometry.MovingCoreSlice

/-! A right inverse of the moving formal coordinate substitution.
The inverse first recovers the raw five base variables, then applies
the inverse mode matrices, then restores the raw two anchors. The
two restorations differ only by product-one term scaling. Fixed
unit anchors force that scaling to be trivial. -/
namespace Brent.Paper2.Geometry.MovingCoreSlice
open MvPowerSeries
open Archive.SparseRat Archive.TransportCheck
open Archive.AmbientChart Archive.AmbientChart.Differential
open Archive.AmbientChart.FormalSource hiding S
open Archive.AnchorNormalization
open MovingCoreFrame
open ActualCoreDimension hiding mark scalar
open scoped BigOperators
noncomputable section

def flatInitialBase (i : Fin 6) : SL :=
  Archive.SeriesCurry.oneVariable (PowerSeries.C (Archive.SixthLine.initialBase i))

def flatInitialTuple : Archive.AnchorNormalization.Tuple SL :=
  fun s m i => Archive.SeriesCurry.oneVariable
    (PowerSeries.C (Archive.SixthLine.initialCore s m i))

theorem flatInitialBase_mark (i : Fin 6) :
    constantCoeff (flatInitialBase i)=1 := by
  rw [flatInitialBase,Archive.SeriesCurry.constant]
  simpa using Archive.SixthLine.initialBase_mark i

def flatContext := context flatInitialBase flatInitialBase_mark

theorem forward_base_eval : forwardFlat.comp flatContext.E=
    (normalizedContext rawContext).E := by
  apply MvPolynomial.ringHom_ext
  · intro q
    simp [flatContext,context,normalizedContext,Archive.SparsePullback.evalCoordinates,
      rawContext,forwardFlat_C]
  · intro i
    change forwardFlat (flatInitialBase i)=normalizedBase rawContext i
    exact forward_initialBase i

def backBase (i : Fin 5) : SL := recoveredBase flatContext i

theorem backBase_mark (i : Fin 5) : constantCoeff (backBase i)=1 :=
  recoveredBase_mark flatContext i

theorem forward_backBase (i : Fin 5) : forwardFlat (backBase i)=rawBase i := by
  rw [backBase,map_recoveredBase flatContext forwardFlat (normalizedContext rawContext)
    forward_base_eval,recovered_forward]
  simp [rawContext,context,six_cast]

def backContext := context (six backBase)
  (by intro i; unfold six; split_ifs <;> simp [backBase_mark])

theorem back_eval : forwardFlat.comp backContext.E=rawContext.E := by
  apply MvPolynomial.ringHom_ext
  · intro q; simp [backContext,rawContext,context,forwardFlat_C]
  · intro i
    change forwardFlat (six backBase i)=six rawBase i
    unfold six
    split_ifs <;> simp [forward_backBase]

def backUnscaled := transform (inverse backContext) flatInitialTuple

theorem backUnscaled_image :
    (fun s m i => forwardFlat (backUnscaled s m i))=
      rescale rawTuple forwardRestore.a forwardRestore.b := by
  have hf : (fun m => (inverse backContext m).map forwardFlat)=inverse rawContext := by
    funext m
    ext i j
    exact map_inverse backContext forwardFlat rawContext back_eval m i j
  have hz : (fun s m i => forwardFlat (flatInitialTuple s m i))=normalizedTuple := by
    funext s m i
    exact forward_initialCore s m i
  calc
    _ = transform (inverse rawContext) normalizedTuple := by
      funext s m i
      rw [backUnscaled,transform_map,hf,hz]
    _ = rescale rawTuple forwardRestore.a forwardRestore.b := by
      change transform (inverse rawContext)
        (rescale (transform (frame rawContext) rawTuple)
          forwardRestore.a forwardRestore.b)=_
      rw [transform_rescale,transform_cancel _ _ (inverse_left rawContext)]

theorem backUnscaled_unit0 (s : Fin 16) : IsUnit (backUnscaled s 0 (ra s)) := by
  apply forwardFlat_reflect_unit
  rw [show forwardFlat (backUnscaled s 0 (ra s))=
    rescale rawTuple forwardRestore.a forwardRestore.b s 0 (ra s) from
      congrFun (congrFun (congrFun backUnscaled_image s) 0) (ra s)]
  simpa [rescale] using (forwardRestore.a s).isUnit.mul (rawTuple_unit0 s)

theorem backUnscaled_unit1 (s : Fin 16) : IsUnit (backUnscaled s 1 (rb s)) := by
  apply forwardFlat_reflect_unit
  rw [show forwardFlat (backUnscaled s 1 (rb s))=
    rescale rawTuple forwardRestore.a forwardRestore.b s 1 (rb s) from
      congrFun (congrFun (congrFun backUnscaled_image s) 1) (rb s)]
  simpa [rescale] using (forwardRestore.b s).isUnit.mul (rawTuple_unit1 s)

def backRestore : Restored backUnscaled ra rb
    (fun s => C (ActualCore.markFactor (s,.u,ra s)))
    (fun s => C (ActualCore.markFactor (s,.v,rb s))) :=
  restore backUnscaled ra rb _ _ backUnscaled_unit0 backUnscaled_unit1
    (fun s => (isUnit_iff_ne_zero.mpr (raw_anchor_units s).1).map C)
    (fun s => (isUnit_iff_ne_zero.mpr (raw_anchor_units s).2).map C)

def backTuple := backRestore.tuple

theorem forward_backTuple :
    (fun s m i => forwardFlat (backTuple s m i))=rawTuple := by
  let a : Fin 16 → Sˣ := fun s => Units.map forwardFlat.toMonoidHom (backRestore.a s)*forwardRestore.a s
  let b : Fin 16 → Sˣ := fun s => Units.map forwardFlat.toMonoidHom (backRestore.b s)*forwardRestore.b s
  have h : (fun s m i => forwardFlat (backTuple s m i))=rescale rawTuple a b := by
    change (fun s m i => forwardFlat (rescale backUnscaled backRestore.a backRestore.b s m i))=_
    rw [rescale_map,backUnscaled_image,rescale_comp]
  rw [h]
  apply rescale_fixed rawTuple a b ra rb rawTuple_unit0 rawTuple_unit1
  · intro s
    rw [←h]
    change forwardFlat (backRestore.tuple s 0 (ra s))=_
    rw [show backRestore.tuple s 0 (ra s)=_ from backRestore.anchor0 s,
      forwardFlat_C,rawTuple_anchor0]
  · intro s
    rw [←h]
    change forwardFlat (backRestore.tuple s 1 (rb s))=_
    rw [show backRestore.tuple s 1 (rb s)=_ from backRestore.anchor1 s,
      forwardFlat_C,rawTuple_anchor1]

def modeFin (m : Mode) : Fin 3 := ⟨ActualCore.modeIndex m,ActualCore.modeIndex_lt m⟩

theorem mode_roundtrip (m : Mode) : MarkedCoreFrameBridge.rawMode (modeFin m)=m := by
  cases m <;> rfl

theorem rawTuple_free (x : Core.FreeFactor ActualCore.data) :
    rawTuple x.val.1 (modeFin x.val.2.1) x.val.2.2=
      X (Sum.inl (Sum.inr x))+C (ActualCore.markFactor x.val) := by
  classical
  change polySeries (Core.factor ActualCore.data
    (x.val.1,MarkedCoreFrameBridge.rawMode (modeFin x.val.2.1),x.val.2.2))=_
  rw [mode_roundtrip]
  have he : (x.val.1,x.val.2.1,x.val.2.2)=x.val := by rcases x.val with ⟨s,m,i⟩; rfl
  rw [he,Core.factor,dif_neg x.property,polySeries_X]
  rfl

/-- Concrete preimage of every raw centered coordinate, including all
142 additional coordinates from the archived ambient reduction. -/
def inverseValues : Vars → SL
  | Sum.inl (Sum.inl i) => backBase i-1
  | Sum.inl (Sum.inr x) =>
    backTuple x.val.1 (modeFin x.val.2.1) x.val.2.2-C (ActualCore.markFactor x.val)
  | Sum.inr i => if h : i.val<141 then X (Archive.SixthLine.indexEquiv (symParam ⟨i.val,h⟩))
    else X (Archive.SixthLine.indexEquiv Archive.SixthLine.cut)

theorem forward_inverseValues (i : Vars) : forwardFlat (inverseValues i)=X i := by
  rcases i with (i|x)|j
  · change forwardFlat (backBase i-1)=_
    rw [map_sub,map_one,forward_backBase,rawBase]
    ring
  · change forwardFlat (backTuple x.val.1 (modeFin x.val.2.1) x.val.2.2-
      C (ActualCore.markFactor x.val))=_
    rw [map_sub,forwardFlat_C,
      show forwardFlat (backTuple x.val.1 (modeFin x.val.2.1) x.val.2.2)=_ from
        congrFun (congrFun (congrFun forward_backTuple x.val.1) (modeFin x.val.2.1)) x.val.2.2,
      rawTuple_free]
    ring
  · change forwardFlat (if h : j.val<141 then _ else _)=_
    by_cases h : j.val<141
    · rw [dif_pos h,forwardFlat_X,source_sym]
    · rw [dif_neg h,forwardFlat_X,source_cut]
      have hj : j=(141 : Extra) := by apply Fin.ext; omega
      rw [hj]

theorem inverseValues_zero (i : Vars) : constantCoeff (inverseValues i)=0 := by
  rw [←forwardFlat_mark,forward_inverseValues,constantCoeff_X]

def reverseFlat : S →+* SL :=
  (substAlgHom (hasSubst_of_constantCoeff_zero inverseValues_zero)).toRingHom

theorem forwardFlat_rightInverse (x : S) : forwardFlat (reverseFlat x)=x := by
  change subst flatValues (subst inverseValues x)=x
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero inverseValues_zero)
    (hasSubst_of_constantCoeff_zero flatValues_zero)]
  have h : (fun i => subst flatValues (inverseValues i))=(X : Vars → S) :=
    funext forward_inverseValues
  rw [h,subst_self,id_eq]

theorem forward_surjective : Function.Surjective forward :=
  (fun y => ⟨reverseFlat y,forwardFlat_rightInverse y⟩ : Function.Surjective forwardFlat).comp
    Archive.SeriesCurry.oneVariable.surjective

end
end Brent.Paper2.Geometry.MovingCoreSlice
