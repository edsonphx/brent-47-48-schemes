import Brent.Paper2.Residual.RelativeDivisor

/-! The source rank test can be performed in physical observables
rather than by computing a new determinant in the nine retained
coordinates. The actual augmented pivot inverse transfers the rank
of those observables to the source differential. -/
namespace Brent.Paper2.Residual.RelativeSourceRank
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart RelativeDivisor
open Spectral.GraphFamilyMembership (jac)

abbrev Source := RelativeDivisor.Source

noncomputable def sourceJac (a : Vars → Source) : Matrix Vars Free Rat :=
  jac a

theorem chain (a : Vars → Source) (ha : ∀ i, constantCoeff (a i)=0)
    (F : ι → PS) [Fintype ι] :
    jac (fun i => subst a (F i))=jac F*sourceJac a := by
  ext i j
  unfold jac sourceJac
  rw [coeff_single_subst ha]
  simp [Matrix.mul_apply]

/-- A unit minor computed using any nine actual physical
observables suffices for injectivity of the source differential.
The observables need not be entries of the retained chart. -/
theorem injective_of_observables (a : Vars → Source)
    (ha : ∀ i, constantCoeff (a i)=0) (F : Free → PS)
    (hF : IsUnit (jac (fun i => subst a (F i))).det) :
    Function.Injective (sourceJac a).mulVec := by
  have hu : IsUnit (jac (fun i => subst a (F i))) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr hF
  intro v w hv
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  rw [chain a ha F,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hv]

/-- The full source differential has image in the tangent space
of the actual relative rank-four divisor. Since the augmented
173-square pivot minor is a unit, a full-rank source differential
forces the nine retained coordinates to have a unit Jacobian. -/
theorem free_unit (a : Vars → Source)
    (ha : ∀ i, constantCoeff (a i)=0)
    (ht : ∀ i : Fin 256, subst a (total i-RelativeTarget.target i)=0)
    (hh : subst a h=0)
    (hinj : Function.Injective (sourceJac a).mulVec) :
    IsUnit (linPart (fun i : Free => a (Sum.inl i))) := by
  let P := coordinates RelativeTarget.target
  let B := linPart (fun i : Free => a (Sum.inl i))
  have hP : IsUnit (jac P) :=
    linear_unit RelativeTarget.target RelativeTarget.target_normal
  have hn (j : Aug) : subst a (P (Sum.inr j))=0 := by
    by_cases hj : j.val<172
    · simpa [P,coordinates,hj] using ht (ActualAnchor.selected ⟨j.val,hj⟩)
    · simpa [P,coordinates,hj] using hh
  have hf (i : Free) : subst a (P (Sum.inl i))=a (Sum.inl i) :=
    substAlgHom_X (hasSubst_of_constantCoeff_zero ha) _
  have hC := chain a ha P
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro v w hv
  apply hinj
  apply Matrix.mulVec_injective_iff_isUnit.mpr hP
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← hC]
  funext i
  cases i with
  | inl i =>
    have hv' := congrFun hv i
    change B.mulVec v i=B.mulVec w i at hv'
    simpa only [jac,Matrix.mulVec,dotProduct,hf,B,linPart] using hv'
  | inr j =>
    simp [jac,Matrix.mulVec,dotProduct,hn]

/-- Constructor which accepts the nine physical observable
derivatives, rather than requiring a second unrelated minor. -/
noncomputable def ofObservables (a : Vars → Source)
    (ha : ∀ i, constantCoeff (a i)=0)
    (ht : ∀ i : Fin 256, subst a (total i-RelativeTarget.target i)=0)
    (hh : subst a h=0)
    (F : Free → PS)
    (hF : IsUnit (jac (fun i => subst a (F i))).det) :
    CompatibleSource where
  a := a
  centered := ha
  totals := ht
  rankFour := hh
  freeUnit := free_unit a ha ht hh (injective_of_observables a ha F hF)

end Brent.Paper2.Residual.RelativeSourceRank
