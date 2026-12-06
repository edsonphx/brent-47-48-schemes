import Brent.Paper2.Residual.PublicationRelativeGroups
import Brent.Paper2.Residual.PublicationPhysicalDeterminant
import Brent.Paper2.Residual.RationalReductionDualNumbers
import Brent.Formal.PowerSeriesDimension
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! Publication items 48 and 49. Identify the actual quotient by the
172 selected equations with its regular ten-dimensional hull, not
merely a surjection to a ten-dimensional power series ring. Record
the determinant residues of the actual rational pivots using the
admissible-denominator subring, never a map from all of Q to F3943. -/

namespace Brent.Paper2.Residual.PublicationRelativeHull
open MvPowerSeries Brent.Formal IsLocalRing
open RelativeAugmentedChart (Free Aug Vars PS total h coordinates)
open RelativePivotHull (Hull HullVars keep project divisor)
open RelativeParameter (parameter normalScale)
open scoped BigOperators
noncomputable section

def pivotIndex (i : Fin 172) : Vars := Sum.inr ⟨i.val,by omega⟩
def pivotCoordinate (i : Fin 172) : PS := X (pivotIndex i)
def selectedEquation (i : Fin 172) : PS :=
  total (ActualAnchor.selected i)-RelativeTarget.target (ActualAnchor.selected i)

def selectedIdeal : Ideal PS := Closure.equationsIdeal selectedEquation

theorem complement_keep :
    (Set.range keep)ᶜ = Set.range pivotIndex := by
  ext v
  constructor
  · intro hv
    cases v with
    | inl a =>
      exact False.elim (hv ⟨Sum.inl a,rfl⟩)
    | inr a =>
      by_cases ha : a.val<172
      · exact ⟨⟨a.val,ha⟩,by rfl⟩
      · have ha' : a=(172 : Aug) := by
          apply Fin.ext
          have hh := a.isLt
          change a.val=172
          omega
        exact False.elim (hv ⟨Sum.inr (0 : Fin 1),by rw [ha']; rfl⟩)
  · rintro ⟨i,rfl⟩ ⟨v,hv⟩
    cases v with
    | inl a => cases hv
    | inr a =>
      have he := congrArg Fin.val (Sum.inr.inj hv)
      have hi := i.isLt
      change 172=i.val at he
      omega

theorem project_kernel :
    RingHom.ker project=Closure.equationsIdeal pivotCoordinate := by
  rw [RelativePivotHull.project,ker_killCompl,complement_keep]
  unfold Closure.equationsIdeal pivotCoordinate
  congr 1
  ext f
  constructor
  · rintro ⟨v,⟨i,rfl⟩,rfl⟩
    exact ⟨i,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨pivotIndex i,⟨i,rfl⟩,rfl⟩

def changeCoordinates : PS ≃+* PS :=
  RelativeAugmentedChart.chart RelativeTarget.target RelativeTarget.target_mark
    RelativeTarget.target_normal

theorem change_pivot (i : Fin 172) :
    changeCoordinates (pivotCoordinate i)=selectedEquation i := by
  unfold changeCoordinates pivotCoordinate
  rw [RelativeAugmentedChart.chart_X]
  simp [pivotIndex,coordinates,selectedEquation,i.isLt]

theorem selectedIdeal_map :
    (Closure.equationsIdeal pivotCoordinate).map changeCoordinates.toRingHom =
      selectedIdeal := by
  rw [Ambient.SliceIdeal.map_equations]
  have he : changeCoordinates.toRingHom ∘ pivotCoordinate = selectedEquation :=
    funext change_pivot
  rw [he]
  rfl

theorem solution_kernel :
    RingHom.ker RelativeTarget.solution=selectedIdeal := by
  apply le_antisymm
  · intro p hp
    have hp' : changeCoordinates.symm p ∈ RingHom.ker project := by
      exact hp
    rw [project_kernel] at hp'
    have hm := Ideal.mem_map_of_mem changeCoordinates.toRingHom hp'
    rw [selectedIdeal_map] at hm
    simpa using hm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact RelativeTarget.solution_pivots i

/-- The completed relative ring with the 172 actual equations. -/
abbrev OriginalRelative := PS ⧸ selectedIdeal

def originalRelativeEquiv : OriginalRelative ≃+* Hull :=
  (Ideal.quotEquivOfEq solution_kernel.symm).trans
    (RingHom.quotientKerEquivOfSurjective
      (RelativePivotHull.solution_surjective RelativeTarget.target
        RelativeTarget.target_mark RelativeTarget.target_normal))

theorem originalRelativeEquiv_mk (p : PS) :
    originalRelativeEquiv (Ideal.Quotient.mk _ p)=RelativeTarget.solution p := by
  simp [originalRelativeEquiv]

theorem hull_dimension : ringKrullDim Hull=10 := by
  change ringKrullDim (MvPowerSeries HullVars Rat)=10
  rw [ringKrullDim_mvPowerSeries]
  simp [HullVars,Free]

theorem hull_regular : IsRegularLocalRing Hull := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hull_dimension]
  have h1 := maximalIdeal_le_span_X HullVars Rat
  have h2 : Ideal.span (Set.range (X : HullVars → Hull)) ≤ maximalIdeal Hull := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [mem_maximalIdeal,mem_nonunits_iff,isUnit_iff_constantCoeff]
    simp
  have hm := le_antisymm h1 h2
  have hcard : (Set.range (X : HullVars → Hull)).encard ≤ (10 : ℕ∞) := by
    rw [← Set.image_univ]
    simpa [HullVars,Free] using Set.encard_image_le (X : HullVars → Hull) Set.univ
  have hh : ((maximalIdeal Hull).spanFinrank : ℕ∞) ≤ (10 : ℕ∞) := by
    rw [hm]
    exact (Submodule.spanFinrank_span_le_encard _).trans hcard
  exact_mod_cast hh

theorem original_relative_dimension : ringKrullDim OriginalRelative=10 := by
  rw [originalRelativeEquiv.ringKrullDim,hull_dimension]

theorem original_relative_regular : IsRegularLocalRing OriginalRelative := by
  letI : IsRegularLocalRing Hull := hull_regular
  exact IsRegularLocalRing.of_ringEquiv originalRelativeEquiv.symm

theorem parameter_regular (a : Hull) (ha : parameter*a=0) : a=0 :=
  (mul_eq_zero.mp ha).resolve_left RelativeParameter.parameter_nonzero

theorem divisor_kernel : RingHom.ker divisor=Ideal.span {parameter} := by
  apply le_antisymm
  · intro f hf
    obtain ⟨e,he⟩ := RelativeReferenceLift.exists_divided f hf
    rw [he]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  · apply Ideal.span_le.mpr
    rintro f hf
    have he : f = parameter := Set.mem_singleton_iff.mp hf
    rw [he]
    exact RelativeReferenceLift.divisor_parameter

theorem exact_divisibility :
    ∃ e : Fin 84 → Hull,
      (∀ i, RelativeDivisor.residual i=parameter*e i) ∧
      (∀ i, constantCoeff (e i)=0) :=
  ⟨PublicationRelativeGroups.error,PublicationRelativeGroups.error_binding,
    PublicationRelativeGroups.error_mark⟩

end
end Brent.Paper2.Residual.PublicationRelativeHull

namespace Brent.Paper2.Residual.PublicationRelativePivots
open RationalReduction
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
abbrev F := ZMod 3943

/-- Determinant reduction on the good-denominator subring. No
executable expansion of a large determinant is required. -/
theorem det_binding {n : Nat}
    (A : Matrix (Fin n) (Fin n) Rat) (B : Matrix (Fin n) (Fin n) F)
    (h : ∀ i j, good (p:=3943) (A i j) ∧ red (p:=3943) (A i j)=B i j) :
    good (p:=3943) A.det ∧ red (p:=3943) A.det=B.det := by
  let C : Matrix (Fin n) (Fin n) (goodSubring 3943) :=
    fun i j => ⟨A i j,(h i j).1⟩
  have hA : C.map (goodSubring 3943).subtype=A := by ext i j; rfl
  have hB : C.map (reductionHom 3943)=B := by ext i j; exact (h i j).2
  have hQ : (goodSubring 3943).subtype C.det=A.det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hA]
  have hF : reductionHom 3943 C.det=B.det := by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hB]
  refine ⟨?_,?_⟩
  · rw [← hQ]
    exact C.det.property
  · rw [← hQ]
    exact hF

theorem physical_pivot :
    good (p:=3943) RationalAnchor.physicalMinor.det ∧
    red (p:=3943) RationalAnchor.physicalMinor.det=2776 := by
  have h := det_binding RationalAnchor.physicalMinor ActualAnchor.physicalMinor
    RationalAnchor.physical_minor_binding
  simpa only [ActualAnchor.physical_minor_det_2776] using h

/-- Only the five determinant-relevant entries of the actual source
vertical differential are needed. The two lower z-derivatives are
not silently claimed to equal their stored modular representatives. -/
noncomputable def verticalReplay : Matrix (Fin 3) (Fin 3) Rat :=
  !![RelativeVerticalFirstRow.firstPivot,0,0;
    0,RelativeEvenDerivative.lowerReplay 0 0,RelativeEvenDerivative.lowerReplay 0 1;
    0,RelativeEvenDerivative.lowerReplay 1 0,RelativeEvenDerivative.lowerReplay 1 1]

def verticalReplayF : Matrix (Fin 3) (Fin 3) F :=
  !![600,0,0;0,2528,1566;0,760,2346]

theorem verticalReplay_det :
    verticalReplay.det=RelativeSourceJets.physicalJac.det := by
  rw [RelativeVerticalFirstRow.reduced_det,Matrix.det_fin_three]
  have h00 := RelativeVerticalRank.actual_lower_binding 0 0
  have h01 := RelativeVerticalRank.actual_lower_binding 0 1
  have h10 := RelativeVerticalRank.actual_lower_binding 1 0
  have h11 := RelativeVerticalRank.actual_lower_binding 1 1
  change RelativeSourceJets.physicalJac 1 1=RelativeEvenDerivative.lowerReplay 0 0 at h00
  change RelativeSourceJets.physicalJac 1 2=RelativeEvenDerivative.lowerReplay 0 1 at h01
  change RelativeSourceJets.physicalJac 2 1=RelativeEvenDerivative.lowerReplay 1 0 at h10
  change RelativeSourceJets.physicalJac 2 2=RelativeEvenDerivative.lowerReplay 1 1 at h11
  rw [h00,h01,h10,h11]
  simp [verticalReplay]

theorem verticalReplay_binding : ∀ i j,
    good (p:=3943) (verticalReplay i j) ∧
      red (p:=3943) (verticalReplay i j)=verticalReplayF i j := by
  intro i j
  fin_cases i <;> fin_cases j
  · change good (p:=3943) RelativeVerticalFirstRow.firstPivot ∧
      red (p:=3943) RelativeVerticalFirstRow.firstPivot=600
    rw [RelativeVerticalFirstRow.firstPivot_eq_replay]
    exact RelativeVerticalFirstRow.firstPivot_certificate
  · exact ⟨good_zero,red_zero⟩
  · exact ⟨good_zero,red_zero⟩
  · exact ⟨good_zero,red_zero⟩
  · exact RelativeEvenDerivative.lowerReplay_certificate 0 0
  · exact RelativeEvenDerivative.lowerReplay_certificate 0 1
  · exact ⟨good_zero,red_zero⟩
  · exact RelativeEvenDerivative.lowerReplay_certificate 1 0
  · exact RelativeEvenDerivative.lowerReplay_certificate 1 1

theorem verticalReplayF_det : verticalReplayF.det=2206 := by decide

theorem vertical_pivot :
    good (p:=3943) RelativeSourceJets.physicalJac.det ∧
      red (p:=3943) RelativeSourceJets.physicalJac.det=2206 := by
  have h := det_binding verticalReplay verticalReplayF verticalReplay_binding
  simpa only [verticalReplay_det,verticalReplayF_det] using h

theorem schur_derivative :
    good (p:=3943) (RationalAnchor.schurDerivative RationalAnchor.normalReceiver 0 2) ∧
      red (p:=3943) (RationalAnchor.schurDerivative RationalAnchor.normalReceiver 0 2)=2831 :=
  RationalAnchor.normal_schur_binding

/-- The order-five minor used as the actual transverse coordinate
has a different derivative from the Schur entry; its modular value
contains the additional unit pivot determinant. -/
theorem normalized_minor_derivative :
    good (p:=3943) RelativeParameter.normalScale ∧
      red (p:=3943) RelativeParameter.normalScale=2332 := by
  rw [RelativeParameter.normalScale,RelativeParameter.jet_binding]
  let rows := Geometry.ActualReceiverMinor.rows
  let cols := Geometry.ActualReceiverMinor.cols
  have hb (i j : Fin 5) :
      good (p:=3943) ((RelativeParameter.truncatedJet.submatrix rows cols) i j).fst ∧
      good (p:=3943) ((RelativeParameter.truncatedJet.submatrix rows cols) i j).snd ∧
      red (p:=3943) ((RelativeParameter.truncatedJet.submatrix rows cols) i j).fst =
        ((Geometry.ActualReceiverMinor.markedJet.submatrix rows cols) i j).fst ∧
      red (p:=3943) ((RelativeParameter.truncatedJet.submatrix rows cols) i j).snd =
        ((Geometry.ActualReceiverMinor.markedJet.submatrix rows cols) i j).snd := by
    have hA := RationalAnchorReduction.slice_binding 0 (rows i)
      (Fin.ofNat 8 ((cols j).val/8)) (Fin.ofNat 8 (cols j).val)
    have hV := RationalAnchorReduction.normal_receiver_binding (rows i)
      (Fin.ofNat 8 ((cols j).val/8)) (Fin.ofNat 8 (cols j).val)
    exact ⟨hA.1,hV.1,hA.2,hV.2⟩
  have h := dual_det_snd_binding _ _ hb
  change good (p:=3943) (Geometry.ActualReceiverMinor.minor RelativeParameter.truncatedJet).snd ∧
    red (p:=3943) (Geometry.ActualReceiverMinor.minor RelativeParameter.truncatedJet).snd =
      (Geometry.ActualReceiverMinor.minor Geometry.ActualReceiverMinor.markedJet).snd at h
  simpa only [Geometry.ActualReceiverMinor.actual_minor_jet] using h

end Brent.Paper2.Residual.PublicationRelativePivots
