import Brent.Paper2.Geometry.AbsoluteVerticalDifferential
import Brent.Paper2.Geometry.AbsoluteComponentBoundary
import Brent.Paper2.Residual.ActualPhysicalClosure
import Brent.Formal.PowerSeriesDimension

/-! The absolute compatible image has an eight-variable prime chain.
We retain A,T,s,r,y and the three principal vertical directions.
The auxiliary reference z is set to its anchor, and no ninth
direction contributes to this bound. The chain is obtained from
formal inversion of eight actual absolute polynomial observables,
not from a tangent-space dimension assertion. -/
namespace Brent.Paper2.Geometry.AbsoluteImageDimension
open MvPowerSeries Brent.Formal
open Residual Nonlinear
open RelativeSourceSubstitution (Source baseMap)
open RelativeAugmentedChart (Free)
open AbsoluteRawDescent AbsoluteVerticalDifferential
open scoped BigOperators
noncomputable section

abbrev Eight := Fin 5 ⊕ Fin 3
abbrev R := MvPowerSeries Eight Rat
abbrev B := AbsoluteAggregates.P ⧸ Bideal

def selected : Eight → Free :=
  Sum.elim (Sum.inl ∘ AbsoluteBaseDifferential.retained) Sum.inr

theorem selected_injective : Function.Injective selected := by decide

def keep (i : Free) : R :=
  if h : ∃ j,selected j=i then X (Classical.choose h) else 0

theorem keep_selected (j : Eight) : keep (selected j)=X j := by
  unfold keep
  rw [dif_pos ⟨j,rfl⟩]
  congr 1
  exact selected_injective (Classical.choose_spec (show ∃ k,selected k=selected j from ⟨j,rfl⟩))

theorem keep_zero (i : Free) : constantCoeff (keep i)=0 := by
  unfold keep
  split <;> simp

def restrict : Source →ₐ[Rat] R :=
  substAlgHom (hasSubst_of_constantCoeff_zero keep_zero)

theorem restrict_mark (x : Source) : constantCoeff (restrict x)=constantCoeff x := by
  let q := constantCoeff x
  have hz : constantCoeff (x-C q)=0 := by simp [q]
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero keep_zero) keep_zero hz
  change constantCoeff (restrict (x-C q))=0 at h
  rw [map_sub,restrict.commutes,map_sub,constantCoeff_C,sub_eq_zero] at h
  exact h

theorem restrict_first (x : Source) (j : Eight) :
    coeff (Finsupp.single j 1) (restrict x)=coeff (Finsupp.single (selected j) 1) x := by
  change coeff (Finsupp.single j 1) (subst keep x)=_
  rw [coeff_single_subst keep_zero,Finset.sum_eq_single (selected j)]
  · rw [keep_selected]
    simp
  · intro i _ hi
    have h : coeff (Finsupp.single j 1) (keep i)=0 := by
      unfold keep
      split
      · rename_i he
        have hn : Classical.choose he≠j := by
          intro hh
          apply hi
          rw [← Classical.choose_spec he,hh]
        simp [coeff_X,hn,Ne.symm hn]
      · simp
    rw [h,mul_zero]
  · simp

theorem source_base_first (x : RelativeTarget.BaseRing) (i : Fin 6) :
    coeff (Finsupp.single (Sum.inl i : Free) 1) (baseMap x)=
      coeff (Finsupp.single i 1) x := by
  change coeff _ (subst RelativeSourceSubstitution.baseIn x)=_
  rw [coeff_single_subst RelativeSourceSubstitution.baseIn_zero,
    Finset.sum_eq_single i]
  · simp [RelativeSourceSubstitution.baseIn]
  · intro j _ h
    simp [RelativeSourceSubstitution.baseIn,coeff_X,h,Ne.symm h]
  · simp

def observables : Eight → AbsoluteAggregates.P
  | .inl i => MvPolynomial.X (.inl i)
  | .inr i => verticalPolynomial i

def eval : AbsoluteAggregates.P →ₐ[Rat] R := restrict.comp seriesMap

def centered (j : Eight) : AbsoluteAggregates.P :=
  observables j-MvPolynomial.C (constantCoeff (eval (observables j)))

def outputs (j : Eight) : R := eval (centered j)

theorem outputs_eq (j : Eight) :
    outputs j=eval (observables j)-C (constantCoeff (eval (observables j))) := by
  simp [outputs,centered]

theorem outputs_centered (j : Eight) : constantCoeff (outputs j)=0 := by
  rw [outputs_eq,map_sub,constantCoeff_C,sub_self]

theorem output_first (i j : Eight) :
    coeff (Finsupp.single j 1) (outputs i)=
      coeff (Finsupp.single (selected j) 1) (seriesMap (observables i)) := by
  rw [outputs_eq,map_sub,coeff_C]
  simp only [Finsupp.single_ne_zero,one_ne_zero,if_false,sub_zero]
  exact restrict_first _ _

theorem base_eval (i : Fin 5) : seriesMap (observables (.inl i))=baseMap (AbsoluteDivisorBinding.bases i) := by
  simp [observables,seriesMap,AbsoluteAggregates.evaluation,AbsoluteAggregates.outputs,
    AbsoluteVerticalDifferential.baseSeries]

def Jbase := AbsoluteBaseDifferential.jac
def Jvertical := RelativeSourceJets.physicalJac
def Jcross : Matrix (Fin 3) (Fin 5) Rat := fun i j =>
  coeff (Finsupp.single (selected (.inl j)) 1) (seriesMap (verticalPolynomial i))

theorem linPart_blocks :
    linPart outputs=Matrix.fromBlocks Jbase 0 Jcross Jvertical := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change coeff (Finsupp.single (.inl j : Eight) 1) (outputs (.inl i))=Jbase i j
    rw [output_first,base_eval,selected,Function.comp_apply,source_base_first]
    exact AbsoluteBaseDifferential.base_first i j
  · change coeff (Finsupp.single (.inr j : Eight) 1) (outputs (.inl i))=0
    rw [output_first,base_eval]
    exact RelativeSourceJets.baseMap_first j _
  · exact output_first _ _
  · change coeff (Finsupp.single (.inr j : Eight) 1) (outputs (.inr i))=Jvertical i j
    rw [output_first]
    exact vertical_first i j

theorem linPart_unit : IsUnit (linPart outputs) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [linPart_blocks,Matrix.det_fromBlocks_zero₁₂]
  exact AbsoluteBaseDifferential.jac_unit.mul RelativeVerticalRank.actual_vertical_unit

def coordinateChange : R ≃+* R :=
  RingEquiv.ofBijective (substAlgHom
    (hasSubst_of_constantCoeff_zero outputs_centered)).toRingHom
      (subst_bijective outputs_centered linPart_unit)

theorem coordinateChange_X (i : Eight) : coordinateChange (X i)=outputs i :=
  substAlgHom_X _ _

theorem eval_kills (p : AbsoluteAggregates.P) (hp : p∈Bideal) : eval p=0 := by
  have h : p∈RingHom.ker seriesMap.toRingHom := kernel_eq.symm ▸ hp
  change seriesMap p=0 at h
  change restrict (seriesMap p)=0
  rw [h,map_zero]

def quotientEval : B →+* R := Ideal.Quotient.lift Bideal eval.toRingHom eval_kills

def chainMap : B →+* R := coordinateChange.symm.toRingHom.comp quotientEval

theorem chainMap_coordinate (j : Eight) :
    chainMap (Ideal.Quotient.mk Bideal (centered j))=X j := by
  change coordinateChange.symm (outputs j)=X j
  rw [← coordinateChange_X,RingEquiv.symm_apply_apply]

def index : Eight ≃ Fin 8 := Fintype.equivFin Eight |>.trans
  (Fin.castOrderIso (by decide : Fintype.card Eight=8)).toEquiv

def variablesBefore (i : Fin 9) : Set Eight := {j | (index j).val<i.val}

def chain : LTSeries (PrimeSpectrum B) :=
  LTSeries.mk 8
    (fun i => PrimeSpectrum.comap chainMap
      ⟨varIdeal (variablesBefore i),inferInstance⟩)
    (by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      let j := index.symm i
      let w := Ideal.Quotient.mk Bideal (centered j)
      change Ideal.comap chainMap (varIdeal (variablesBefore i.castSucc)) <
        Ideal.comap chainMap (varIdeal (variablesBefore i.succ))
      apply lt_of_le_of_ne
      · apply Ideal.comap_mono
        apply Ideal.span_mono
        apply Set.image_mono
        intro x hx
        exact Nat.lt.step hx
      · intro he
        have hmem : w∈Ideal.comap chainMap (varIdeal (variablesBefore i.succ)) := by
          change chainMap w∈varIdeal _
          rw [chainMap_coordinate]
          apply Ideal.subset_span
          exact ⟨j,by simp [variablesBefore,j],rfl⟩
        rw [← he] at hmem
        change chainMap w∈varIdeal _ at hmem
        rw [chainMap_coordinate] at hmem
        exact X_not_mem_varIdeal (k:=Rat)
          (show j∉variablesBefore i.castSucc by simp [variablesBefore,j]) hmem)

/-- The actual absolute compatible prime has dimension at least
eight. This proof constructs strict prime contractions; a full-rank
relative tangent space is not used as a surrogate for dimension. -/
theorem compatible_dimension : (8 : WithBot ℕ∞)≤ringKrullDim B :=
  Order.LTSeries.length_le_krullDim chain

theorem strict_absolute (hr : ActualPhysicalClosure.ReceivingCompatible) :
    AbsoluteTransverseImage.Cideal<Bideal := by
  let hc := ActualPhysicalClosure.aggregate_compatible_of_receiving hr
  apply AbsoluteRankSeparation.strict_absolute_of_inclusion
  exact AbsoluteDivisorSpecialization.absolute_inclusion hc
    (RelativeSourceSections.actual_vertical_unit hc)

theorem transverse_at_original_mark (hr : ActualPhysicalClosure.ReceivingCompatible) :
    AbsoluteTransverseImage.Cideal≤AffinePrimeImage.mark AbsoluteAggregates.point :=
  (strict_absolute hr).le.trans AbsoluteComponentBoundary.compatible_at_original_mark

/-- Exact nine-dimensional lower bound on the actual transverse
absolute image at the original rational DPS48 point. The sole
remaining source hypothesis is the receiving compatibility identity. -/
theorem transverse_dimension (hr : ActualPhysicalClosure.ReceivingCompatible) :
    (9 : WithBot ℕ∞)≤ringKrullDim
      (AffinePrimeImage.LocalImage AbsoluteAggregates.point
        AbsoluteTransverseImage.Cideal (transverse_at_original_mark hr)) := by
  exact AffinePrimeImage.local_image_dimension_succ AbsoluteAggregates.point
    AbsoluteTransverseImage.Cideal Bideal (strict_absolute hr)
    AbsoluteComponentBoundary.compatible_at_original_mark 8 compatible_dimension

end
end Brent.Paper2.Geometry.AbsoluteImageDimension
