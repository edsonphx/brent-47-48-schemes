import Brent.Paper2.Residual.RelativeAugmentedChart
import Brent.Paper2.Ambient.NormalCoefficients

/-! Kill precisely the 172 total pivot coordinates, retaining the
nine divisor coordinates and the actual receiver minor. This gives
the ten-variable regular completed physical ring, and its
nine-variable divisor, from the same augmented coordinate inverse. -/
namespace Brent.Paper2.Residual.RelativePivotHull
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart
open Archive.AmbientChart.SeriesJets
open Ambient.NormalSlice

abbrev HullVars := Free ⊕ Fin 1
abbrev Hull := MvPowerSeries HullVars Rat
abbrev Divisor := MvPowerSeries Free Rat

def keep : HullVars ↪ Vars where
  toFun := Sum.elim Sum.inl (fun _ => Sum.inr 172)
  inj' := by
    intro i j hij
    cases i <;> cases j <;> simp_all
    exact Subsingleton.elim _ _

noncomputable def project : PS →+* Hull :=
  (killCompl (R:=Rat) keep).toRingHom

theorem project_surjective : Function.Surjective project :=
  killCompl_surjective keep

theorem project_free (i : Free) :
    project (X (Sum.inl i))=X (Sum.inl i : HullVars) := by
  exact killCompl_X keep (Sum.inl i)

theorem project_h :
    project (X (Sum.inr (172 : Aug)))=X (Sum.inr (0 : Fin 1)) := by
  exact killCompl_X keep (Sum.inr 0)

theorem project_pivot (i : Fin 172) :
    project (X (Sum.inr (⟨i.val,by omega⟩ : Aug)))=0 := by
  apply killCompl_X_eq_zero
  rintro ⟨j,hj⟩
  cases j with
  | inl j => cases hj
  | inr j =>
    have hh := congrArg Fin.val (Sum.inr.inj hj)
    have hi := i.isLt
    change 172=i.val at hh
    omega

noncomputable def solution (target : Fin 256 → PS)
    (hm : ∀ i, constantCoeff (target i)=
      RelativePairChart.packedTotal (RingHom.id Rat) 0 i)
    (ht : ∀ i j, first (Sum.inr j : Vars) (target i)=0) :
    PS →+* Hull :=
  project.comp (chart target hm ht).symm.toRingHom

theorem solution_surjective (target : Fin 256 → PS) (hm ht) :
    Function.Surjective (solution target hm ht) :=
  project_surjective.comp (chart target hm ht).symm.surjective

theorem solution_coordinate (target : Fin 256 → PS) (hm ht) (i : Vars) :
    solution target hm ht (coordinates target i)=project (X i) := by
  change project ((chart target hm ht).symm (coordinates target i))=_
  rw [← chart_X target hm ht i,RingEquiv.symm_apply_apply]

theorem solution_pivots (target : Fin 256 → PS) (hm ht) (i : Fin 172) :
    solution target hm ht
      (total (ActualAnchor.selected i)-target (ActualAnchor.selected i))=0 := by
  have hi : (⟨i.val,by omega⟩ : Aug).val<172 := i.isLt
  have hh := solution_coordinate target hm ht (Sum.inr ⟨i.val,by omega⟩)
  simpa [coordinates,hi,project_pivot i] using hh

theorem solution_h (target : Fin 256 → PS) (hm ht) :
    solution target hm ht h=X (Sum.inr (0 : Fin 1)) := by
  have hh := solution_coordinate target hm ht (Sum.inr (172 : Aug))
  simpa [coordinates,project_h] using hh

theorem solution_free (target : Fin 256 → PS) (hm ht) (i : Free) :
    solution target hm ht (X (Sum.inl i))=X (Sum.inl i : HullVars) := by
  simpa [coordinates,project_free] using
    solution_coordinate target hm ht (Sum.inl i)

/-- The coefficient h is literally a free formal variable. This
proves its nonvanishing and regularity in the same pivot hull. -/
theorem h_nonzero (target : Fin 256 → PS) (hm ht) :
    solution target hm ht h≠0 := by
  rw [solution_h]
  exact X_ne_zero _

noncomputable def residual (target : Fin 256 → PS) (hm ht)
    (i : Fin 84) : Hull :=
  solution target hm ht
    (total (ActualAnchor.omitted i)-target (ActualAnchor.omitted i))

noncomputable def divisor : Hull →+* Divisor :=
  restrict (k:=Rat) (σ:=Free) (ν:=Fin 1)

theorem divisor_h (target : Fin 256 → PS) (hm ht) :
    divisor (solution target hm ht h)=0 := by
  rw [solution_h]
  apply killCompl_X_eq_zero
  rintro ⟨j,hj⟩
  cases hj

/-- Exact principal-ideal factorization, once the compatible
divisor has been identified. This is a statement about the
completed local ring, not about any finite Taylor truncation. -/
theorem factor (target : Fin 256 → PS) (hm ht)
    (hz : ∀ i, divisor (residual target hm ht i)=0) :
    ∃ e : Fin 84 → Hull, ∀ i,
      residual target hm ht i=solution target hm ht h*e i := by
  obtain ⟨D,hD⟩ := Ambient.NormalCoefficients.normal_division
    (residual target hm ht) hz
  refine ⟨fun i => D i 0,?_⟩
  intro i
  have hh := congrFun hD i
  rw [solution_h]
  simpa [Matrix.mulVec,dotProduct,normal,Fin.sum_univ_one,mul_comm] using hh.symm

/-- Dominance of the compatible divisor is sufficient for the
principal-ideal factorization; no separate 84 divisibilities are
needed if the compatible specialization is injective. -/
theorem factor_of_dominance {S : Type*} [CommRing S]
    (target : Fin 256 → PS) (hm ht)
    (b : Divisor →+* S) (hb : Function.Injective b)
    (hz : ∀ i, b (divisor (residual target hm ht i))=0) :
    ∃ e : Fin 84 → Hull, ∀ i,
      residual target hm ht i=solution target hm ht h*e i := by
  apply factor target hm ht
  intro i
  apply hb
  simpa using hz i

/-- If all omissions vanish, every actual packed total equation
holds in the ten-dimensional formal ring. -/
theorem all_total (target : Fin 256 → PS) (hm ht)
    (hg : residual target hm ht=0) (i : Fin 256) :
    solution target hm ht (total i)=solution target hm ht (target i) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  by_cases hs : ∃ j, ActualAnchor.selected j=i
  · obtain ⟨j,rfl⟩ := hs
    exact solution_pivots target hm ht j
  · have ho : ∃ j, ActualAnchor.omitted j=i := by
      by_contra hno
      exact hs ((ActualAnchor.partition i).mpr hno)
    obtain ⟨j,rfl⟩ := ho
    exact congrFun hg j

end Brent.Paper2.Residual.RelativePivotHull
