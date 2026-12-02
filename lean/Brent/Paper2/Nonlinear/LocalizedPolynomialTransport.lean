import Mathlib.RingTheory.Localization.Integral

/-! Transport of a polynomial expression with localized coefficients.
Only the expression itself needs a representative in the regular ring.
The coefficient denominators are cleared before injectivity is used and
are canceled afterwards as units in the target ring. -/
namespace Brent.Paper2.Nonlinear.LocalizedPolynomialTransport

variable {R F A K S : Type*}
  [CommRing R] [CommRing F] [CommRing A] [CommRing K] [CommRing S]
  [Algebra R F]

/-- An exact generic polynomial identity survives transport through a
regular representative. The maps on the localized coefficient ring need
not extend to maps on the generic ambient ring. -/
theorem eval₂_of_generic_eq (M : Submonoid R) [IsLocalization M F]
    (coefficientLift : R →+* A) (emb : A →+* K) (transport : A →+* S)
    (genericCoeff : F →+* K) (targetCoeff : F →+* S)
    (hemb : emb.comp coefficientLift=genericCoeff.comp (algebraMap R F))
    (htransport : transport.comp coefficientLift=targetCoeff.comp (algebraMap R F))
    (hinj : Function.Injective emb)
    (a x : A) (p : Polynomial F)
    (h : emb a=p.eval₂ genericCoeff (emb x)) :
    transport a=p.eval₂ targetCoeff (transport x) := by
  let q := IsLocalization.integerNormalization M p
  obtain ⟨d,hd,hq⟩ := IsLocalization.integerNormalization_spec M p
  have clearedGeneric (t : K) :
      q.eval₂ (genericCoeff.comp (algebraMap R F)) t=
        genericCoeff (algebraMap R F d)*p.eval₂ genericCoeff t := by
    rw [← Polynomial.eval₂_map,hq,
      ← IsScalarTower.algebraMap_smul F d p,Polynomial.eval₂_smul]
  have clearedTarget (t : S) :
      q.eval₂ (targetCoeff.comp (algebraMap R F)) t=
        targetCoeff (algebraMap R F d)*p.eval₂ targetCoeff t := by
    rw [← Polynomial.eval₂_map,hq,
      ← IsScalarTower.algebraMap_smul F d p,Polynomial.eval₂_smul]
  have hinclude : emb (coefficientLift d)=genericCoeff (algebraMap R F d) :=
    DFunLike.congr_fun hemb d
  have ha : coefficientLift d*a=q.eval₂ coefficientLift x := by
    apply hinj
    rw [map_mul,hinclude,h,Polynomial.hom_eval₂,hemb,clearedGeneric]
  have ht := congrArg transport ha
  rw [map_mul,Polynomial.hom_eval₂,htransport,clearedTarget] at ht
  have hincludeTarget : transport (coefficientLift d)=targetCoeff (algebraMap R F d) :=
    DFunLike.congr_fun htransport d
  rw [hincludeTarget] at ht
  exact ((IsLocalization.map_units F (⟨d,hd⟩ : M)).map targetCoeff).mul_left_cancel ht

end Brent.Paper2.Nonlinear.LocalizedPolynomialTransport
