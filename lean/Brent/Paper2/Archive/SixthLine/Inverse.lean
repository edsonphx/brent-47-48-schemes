import Brent.Paper2.Archive.SixthLine.Coordinates
import Brent.Formal.FormalInverse

/-! The sixth-line change of base is formally invertible: its
498 retained columns are standard coordinate columns, and the
cut coordinate has unit derivative in the new time variable. -/
namespace Brent.Paper2.Archive.SixthLine
open AmbientChart.FormalSource Brent.Formal MvPowerSeries
open scoped BigOperators

noncomputable def linearMatrix : Matrix Source Source Rat :=
  fun i j => coeff (Finsupp.single (indexEquiv j) 1) (flatCoordinates i)

theorem linear_retained (i j : Source) (hj : j≠cut) :
    linearMatrix i j=if i=j then 1 else 0 := flat_retained_jet i j hj

theorem linear_cut : linearMatrix cut cut=1 := flat_cut_jet

theorem kernel_zero (v : Source → Rat) (hv : linearMatrix.mulVec v=0) : v=0 := by
  have hcut : v cut=0 := by
    have h := congrFun hv cut
    change (∑ j : Source,linearMatrix cut j*v j)=0 at h
    rw [Finset.sum_eq_single cut,linear_cut,one_mul] at h
    · exact h
    · intro j _ hj
      simp [linear_retained cut j hj,Ne.symm hj]
    · simp
  funext i
  by_cases hi : i=cut
  · subst i; exact hcut
  · have h := congrFun hv i
    change (∑ j : Source,linearMatrix i j*v j)=0 at h
    rw [Finset.sum_eq_single i,linear_retained i i hi,if_pos rfl,one_mul] at h
    · exact h
    · intro j _ hj
      by_cases hc : j=cut
      · subst j; simp [hcut]
      · simp [linear_retained i j hc,Ne.symm hj]
    · simp

theorem linear_unit : IsUnit linearMatrix := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro a b h
  apply sub_eq_zero.mp
  apply kernel_zero
  rw [Matrix.mulVec_sub,h,sub_self]

noncomputable def flatSubstitution : MvPowerSeries Source Rat →+* Flat :=
  (substAlgHom (hasSubst_of_constantCoeff_zero flat_mark)).toRingHom

theorem flatSubstitution_bijective : Function.Bijective flatSubstitution := by
  have h := subst_bijective_equiv indexEquiv.symm flat_mark
    (show IsUnit (Matrix.of fun i j : Source =>
        coeff (Finsupp.single (indexEquiv j) 1) (flatCoordinates i)) from linear_unit)
  exact h

noncomputable def substitution : MvPowerSeries Source Rat →+* Iterated :=
  SeriesCurry.oneVariable.symm.toRingHom.comp flatSubstitution

theorem substitution_bijective : Function.Bijective substitution :=
  SeriesCurry.oneVariable.symm.bijective.comp flatSubstitution_bijective

noncomputable def coordinateEquiv : MvPowerSeries Source Rat ≃+* Iterated :=
  RingEquiv.ofBijective substitution substitution_bijective

theorem substitution_X (i : Source) :
    substitution (X i)=coordinates i := by
  change SeriesCurry.oneVariable.symm (flatSubstitution (X i))=_
  rw [show flatSubstitution (X i)=flatCoordinates i from substAlgHom_X _ _]
  exact SeriesCurry.oneVariable.symm_apply_apply _

theorem flatten_scalar (r : Rat) : SeriesCurry.oneVariable (scalarC r)=C r := by
  ext m
  change coeff m (SeriesCurry.flatten (scalarC r))=_
  rw [SeriesCurry.coeff_flatten]
  by_cases h : m=0
  · subst m
    simp [scalarC,coeff_zero_eq_constantCoeff_apply]
  · have hs : ¬ (SeriesCurry.split m).1=0 ∨ ¬ (SeriesCurry.split m).2=0 := by
      by_contra hn
      push_neg at hn
      apply h
      apply SeriesCurry.split.injective
      rw [map_zero]
      exact Prod.ext hn.1 hn.2
    rcases hs with ha|hb
    · by_cases hb : (SeriesCurry.split m).2=0 <;> simp [scalarC,coeff_C,h,ha,hb]
    · simp [scalarC,coeff_C,h,hb]

theorem substitution_C (r : Rat) : substitution (C r)=scalarC r := by
  apply SeriesCurry.oneVariable.injective
  rw [flatten_scalar]
  change SeriesCurry.oneVariable (SeriesCurry.oneVariable.symm (flatSubstitution (C r)))=_
  rw [RingEquiv.apply_symm_apply]
  simp [flatSubstitution]

end Brent.Paper2.Archive.SixthLine
