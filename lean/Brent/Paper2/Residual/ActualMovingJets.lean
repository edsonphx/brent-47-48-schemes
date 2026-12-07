import Brent.Paper2.Residual.ActualAlternateMarks

/-! Chain rule for the two actual source sections along the prescribed
physical normal. Used solely to identify the marks of the divided
moving references, after their exact divisibility has been proved. -/
namespace Brent.Paper2.Residual.ActualMovingJets
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart (Vars Free PS coordinates)
open RelativePivotHull (Hull HullVars keep)
open RelativeNormal (hullJet weightedJet directional ambientDirection)
open RelativeSourceSections
open RelativeSourceJets (jet)
open Archive.AmbientChart.SeriesJets (first)
noncomputable section

theorem weighted_subst {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ]
    (v : τ → Rat) (a : σ → MvPowerSeries τ Rat)
    (ha : ∀ i,constantCoeff (a i)=0) (p : MvPowerSeries σ Rat) :
    (weightedJet v (subst a p)).snd=
      ∑ i : σ, first i p*(weightedJet v (a i)).snd := by
  simp only [RelativeNormal.weightedJet_snd,directional,first]
  simp_rw [coeff_single_subst ha,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def intoAmbient (i : HullVars) : PS :=
  coordinates RelativeTarget.target (keep i)

theorem intoAmbient_zero (i : HullVars) :
    constantCoeff (intoAmbient i)=0 :=
  RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark _

theorem hullJet_apply (p : Hull) :
    hullJet p=weightedJet ambientDirection (subst intoAmbient p) := by
  change weightedJet ambientDirection
    (subst (coordinates RelativeTarget.target) (rename keep p))=_
  rw [rename_eq_subst,subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero (fun i : HullVars => constantCoeff_X (keep i)))
    (hasSubst_of_constantCoeff_zero
      (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark))]
  congr 2
  funext i
  exact substAlgHom_X (hasSubst_of_constantCoeff_zero
    (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark)) (keep i)

theorem hullJet_chain {σ : Type*} [Fintype σ] [DecidableEq σ]
    (a : σ → Hull) (ha : ∀ i,constantCoeff (a i)=0)
    (p : MvPowerSeries σ Rat) :
    (hullJet (subst a p)).snd=∑ i : σ, first i p*(hullJet (a i)).snd := by
  rw [hullJet_apply,subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero ha)
    (hasSubst_of_constantCoeff_zero intoAmbient_zero)]
  have hz : ∀ i,constantCoeff (subst intoAmbient (a i))=0 := fun i =>
    constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero intoAmbient_zero)
      intoAmbient_zero (ha i)
  rw [weighted_subst _ _ hz]
  simp_rw [← hullJet_apply]

theorem section_jet (s : RelativeDivisor.CompatibleSource) (v : Free → Rat)
    (p : Source) :
    hullJet (sectionMap s v p)=weightedJet v p := by
  apply TrivSqZeroExt.ext
  · rw [RelativeNormal.hullJet_fst,section_mark]
    rfl
  · change (hullJet (subst (sectionVar s v) p)).snd=_
    rw [hullJet_chain _ (sectionVar_mark s v),RelativeNormal.weightedJet_snd]
    have hv (i : Free) : (hullJet (sectionVar s v i)).snd=v i :=
      RelativeReferenceLift.liftWithJet_snd _ _
    simp_rw [hv]
    unfold directional
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem zero_section (s : RelativeDivisor.CompatibleSource) (p : Source) :
    hullJet (graphSection s 0 p)=Brent.Jets.constant Rat (constantCoeff p) := by
  rw [graphSection,section_jet]
  apply TrivSqZeroExt.ext
  · rfl
  · simp [RelativeNormal.weightedJet_snd,directional,velocity,Brent.Jets.constant]

theorem one_section (s : RelativeDivisor.CompatibleSource) (p : Source) :
    hullJet (graphSection s 1 p)=jet 0 p := by
  rw [graphSection,section_jet]
  apply TrivSqZeroExt.ext
  · rfl
  · change directional (velocity 1) p=first (Sum.inr (0 : Fin 3)) p
    simp [directional,velocity]

end
end Brent.Paper2.Residual.ActualMovingJets
