import Brent.Paper2.Geometry.Specialization
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! Localize the generic transverse arc at the actual marked point.
The arc need not be centered at that closed point: it reduces to
the generic point of the compatible image. Nonvanishing at the
mark implies nonvanishing at the generic point, so every required
denominator is a unit in the formal arc ring. -/
namespace Brent.Paper2.Geometry.LocalArc
open PowerSeries

variable {A B L k : Type*} [CommRing A] [CommRing B] [IsDomain B]
  [Field L] [Field k]
variable (p : A →+* k) (b : A →+* B) (a : A →+* PowerSeries L)
  (mark : B →+* k) (j : B →+* L)
  (hmark : mark.comp b=p) (hred : constantCoeff.comp a=j.comp b)

local instance : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p

include hmark hred in
theorem denominators_unit (hj : Function.Injective j)
    (s : (RingHom.ker p).primeCompl) : IsUnit (a s) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply Ne.isUnit
  intro hzero
  have h := DFunLike.congr_fun hred (s : A)
  change constantCoeff (a s)=j (b s) at h
  have hb : b s=0 := hj (by rw [← h,hzero,map_zero])
  have hm := DFunLike.congr_fun hmark (s : A)
  change mark (b s)=p s at hm
  rw [hb,map_zero] at hm
  exact s.2 hm.symm

noncomputable def arcAtMark (hj : Function.Injective j) :
    Localization.AtPrime (RingHom.ker p) →+* PowerSeries L :=
  IsLocalization.lift (M:=(RingHom.ker p).primeCompl)
    (denominators_unit p b a mark j hmark hred hj)

theorem arcAtMark_algebraMap (hj : Function.Injective j) (x : A) :
    arcAtMark p b a mark j hmark hred hj
      (algebraMap A (Localization.AtPrime (RingHom.ker p)) x)=a x :=
  IsLocalization.lift_eq _ _

theorem witness_survives (hj : Function.Injective j) (w : A) (hw : a w≠0) :
    arcAtMark p b a mark j hmark hred hj
      (algebraMap A (Localization.AtPrime (RingHom.ker p)) w)≠0 := by
  rw [arcAtMark_algebraMap]
  exact hw

end Brent.Paper2.Geometry.LocalArc
