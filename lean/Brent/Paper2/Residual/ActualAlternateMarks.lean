import Brent.Paper2.Residual.ActualGroupFrames

/-! Exact anchor of the regularized alternate receiver matrices.
The full formal division was established before this calculation.
Only the marked residue of the quotient is calculated by jets. -/
namespace Brent.Paper2.Residual.ActualAlternateMarks
open scoped BigOperators
open MvPowerSeries
open RelativePivotHull (Hull)
open RelativeNormal (hullJet hullJet_fst hullJet_C)
open RelativeReferenceLift
open RelativeActualTensor (pair)
open RelativeMovingFrames (physicalReceiver upperSelect)
open RelativeAlternateReferences
open RelativePhysicalError (combine permute)
open RationalAnchor (I)
noncomputable section

abbrev M (R : Type*) := Matrix I I R

theorem pair_map (g : Fin 2) (k : I) :
    pair g k=(RelativePairChart.pair C RelativeAugmentedChart.x g k).map
      RelativeTarget.solution :=
  (RelativePairChart.map_pair C RelativeTarget.solution RelativeAugmentedChart.x g k).symm

theorem pair_jet (g : Fin 2) (k i j : I) :
    hullJet (pair g k i j)=
      (⟨RationalAnchor.T g k i j,RationalAnchor.normal g k i j⟩ : DualNumber Rat) := by
  rw [pair_map,Matrix.map_apply,hullJet_solution]
  have he := RelativePairChart.map_pair C RelativeNormal.ambientJet
    RelativeAugmentedChart.x g k
  rw [RelativeNormal.ambientJet_const,RelativeNormal.ambientJet_pair] at he
  rw [← Matrix.map_apply,he]
  exact RelativeNormal.pair_jet_binding g k i j

theorem pair_mark (g : Fin 2) (k : I) :
    (pair g k).map constantCoeff=RationalAnchor.T g k := by
  ext i j
  rw [Matrix.map_apply,← hullJet_fst,pair_jet]
  rfl

theorem frameJet (g : Fin 9) (k : Fin 4) (i : I) :
    hullJet (frame g k i)=
      Brent.Jets.constant Rat (RationalAnchor.W g k i) := by
  change hullJet (C _)=_
  exact hullJet_C _

theorem rawJet (g : Fin 9) (k : Fin 4) (i j : I) :
    hullJet (raw g k i j)=
      (⟨RationalAnchor.tt g 0 k i j,
        RationalAnchor.combine g (RationalAnchor.normal 0) k i j⟩ : DualNumber Rat) := by
  unfold raw combine
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,
    frameJet,permute]
  split <;> try split
  all_goals
    simp only [pair_jet,Brent.Jets.constant]
    apply TrivSqZeroExt.ext <;>
      simp [RationalAnchor.tt,RationalAnchor.combine,RationalAnchor.permute,
        Nonlinear.Receiving.cache_eq,Matrix.sum_apply,Matrix.smul_apply,
        smul_eq_mul,DualNumber.snd_mul,*]

theorem raw_mark (g : Fin 9) (k : Fin 4) :
    (raw g k).map constantCoeff=RationalAnchor.tt g 0 k := by
  ext i j
  rw [Matrix.map_apply,← hullJet_fst,rawJet]
  rfl

theorem column_jet (s : RelativeDivisor.CompatibleSource) (i j : I) :
    hullJet (columnFrame s i j)=
      Brent.Jets.constant Rat ((1 : M Rat) i j) := by
  apply TrivSqZeroExt.ext
  · rw [hullJet_fst,← Matrix.map_apply,columnFrame_mark]
    rfl
  · unfold columnFrame
    split
    · exact alternateFrame_snd s _ _
    · split <;> simp [Brent.Jets.constant]

theorem changed_jet (s : RelativeDivisor.CompatibleSource) (g : Fin 9)
    (k : Fin 4) (i j : I) :
    hullJet (changed s g k i j)=hullJet (raw g k i j) := by
  unfold changed
  rw [Matrix.mul_apply,map_sum]
  simp_rw [map_mul,column_jet]
  simp [Brent.Jets.constant,Matrix.one_apply]

theorem normal_first_columns (g : Fin 9)
    (hg : RationalAnchor.mode g=1 ∨ RationalAnchor.mode g=2)
    (k : Fin 4) (i j : I) (hj : j.val<4) :
    RationalAnchor.combine g (RationalAnchor.normal 0) k i j=
      RationalAnchor.combine g RationalAnchor.normalReceiver k i j := by
  unfold RationalAnchor.combine
  simp only [Nonlinear.Receiving.cache_eq,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  congr 1
  rcases hg with hg|hg <;>
    simp [RationalAnchor.permute,hg,RationalAnchor.normalReceiver,hj]

theorem regular_mark
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : RationalAnchor.mode g=1 ∨ RationalAnchor.mode g=2)
    (k : Fin 4) :
    (regular P hP s hs g hg k).map constantCoeff=
      RationalAnchor.regularReceiver g k := by
  rw [regular,regularColumns_mark]
  ext i j
  have hg1 : g≠1 := by intro h; subst g; simp [RationalAnchor.mode] at hg
  have hg2 : g≠2 := by intro h; subst g; simp [RationalAnchor.mode] at hg
  have hg0 : RationalAnchor.mode g≠0 := by omega
  unfold RationalAnchor.regularReceiver
  simp only [hg1,hg2,hg0,if_false]
  by_cases hj : j.val<4
  · simp only [hj,if_true,changed_jet,rawJet]
    exact normal_first_columns g hg k i j hj
  · simp only [hj,if_false,← hullJet_fst,changed_jet,rawJet]

theorem receiver_anchor_unit (g : Fin 9) :
    IsUnit ((RationalAnchor.regularReceiver g 0) : M Rat) := by
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).2.1)
  change (RationalAnchor.group g).Rinv*RationalAnchor.regularReceiver g 0=1 at h
  exact isUnit_of_mul_isUnit_right (show IsUnit
    ((RationalAnchor.group g).Rinv*RationalAnchor.regularReceiver g 0) by rw [h]; exact isUnit_one)

theorem regular_unit
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : RationalAnchor.mode g=1 ∨ RationalAnchor.mode g=2) :
    IsUnit (regular P hP s hs g hg 0) :=
  reference_unit _ (by rw [regular_mark P hP s hs g hg]; exact receiver_anchor_unit g)

theorem ratio_actual
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hP : P.T=RelativeFrameAt.slices)
    (s : RelativeDivisor.CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (g : Fin 9) (hg : RationalAnchor.mode g=1 ∨ RationalAnchor.mode g=2) (k : Fin 4) :
    (regular P hP s hs g hg k*
      (↑(regular_unit P hP s hs g hg).unit⁻¹ : M Hull))*raw g 0=raw g k :=
  ratio_binding P hP s hs g hg k (regular_unit P hP s hs g hg)

end
end Brent.Paper2.Residual.ActualAlternateMarks
