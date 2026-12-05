import Brent.Paper2.Residual.ActualGroupGrading

/-! Bind every target pencil to the varying nine-variable physical
source before transporting it through the two actual graph sections.
This uses the base substitution on full formal series, not just
equality of marks and derivatives. -/
namespace Brent.Paper2.Residual.ActualTargetBinding
open scoped BigOperators
open MvPowerSeries Brent.Formal Nonlinear
open RelativeAugmentedChart (PS coordinates chart)
open RelativePivotHull (Hull HullVars keep project)
open RelativeSourceSubstitution (Source ctx baseMap)
open RelativeSourceSections (graphSection section_reference_baseMap velocity)
open ActualGroupReferences
open RationalAnchor (I mode)
open ActualGroupFrames
noncomputable section

def hullBase (i : Fin 6) : Hull := X (Sum.inl (Sum.inl i))
theorem hullBase_zero (i : Fin 6) : constantCoeff (hullBase i)=0 := constantCoeff_X _

theorem chart_base (p : RelativeTarget.BaseRing) :
    chart RelativeTarget.target RelativeTarget.target_mark RelativeTarget.target_normal
      (subst RelativeTarget.baseIn p)=subst RelativeTarget.baseIn p := by
  change subst (coordinates RelativeTarget.target) (subst RelativeTarget.baseIn p)=_
  rw [subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero RelativeTarget.baseIn_zero)
    (hasSubst_of_constantCoeff_zero
      (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark))]
  congr 1
  funext i
  change subst (coordinates RelativeTarget.target) (X (Sum.inl (Sum.inl i)))=_
  rw [show subst (coordinates RelativeTarget.target) (X (Sum.inl (Sum.inl i)))=
    coordinates RelativeTarget.target (Sum.inl (Sum.inl i)) from
      substAlgHom_X (hasSubst_of_constantCoeff_zero
        (RelativeAugmentedChart.coordinates_mark RelativeTarget.target RelativeTarget.target_mark)) _]
  rfl

theorem project_subst_base (p : RelativeTarget.BaseRing) :
    project (subst RelativeTarget.baseIn p)=subst hullBase p := by
  ext m
  change coeff m (killCompl keep (subst RelativeTarget.baseIn p))=_
  rw [coeff_killCompl,
    coeff_subst (hasSubst_of_constantCoeff_zero RelativeTarget.baseIn_zero),
    coeff_subst (hasSubst_of_constantCoeff_zero hullBase_zero)]
  apply congrArg finsum
  funext d
  have hp : project (d.prod (fun i e => RelativeTarget.baseIn i^e))=
      d.prod (fun i e => hullBase i^e) := by
    simp [Finsupp.prod,map_prod,map_pow,RelativeTarget.baseIn,hullBase,
      RelativePivotHull.project_free]
  rw [← hp]
  rfl

theorem solution_base (p : RelativeTarget.BaseRing) :
    RelativeTarget.solution (subst RelativeTarget.baseIn p)=subst hullBase p := by
  change project ((chart RelativeTarget.target RelativeTarget.target_mark
    RelativeTarget.target_normal).symm (subst RelativeTarget.baseIn p))=_
  conv_lhs => rw [← chart_base p,RingEquiv.symm_apply_apply]
  exact project_subst_base p

def sourceTotal (k : I) : M Source :=
  fun i j => baseMap (RelativeTarget.liftTotal k i j)

theorem sourceTotal_emb (k : I) :
    (sourceTotal k).map ctx.emb=
      Receiving.sliceChange (Receiving.total RelativeTargetBinding.referenceSource) k := by
  rw [← RelativeTargetBinding.reference_total]
  ext i j
  change ctx.emb (baseMap (RelativeTarget.liftTotal k i j))=
    RelativeGraphSource.fieldMap (RelativeTarget.totalField k i j)
  rw [← RelativeGraphSource.fieldMap_base,RelativeTarget.liftTotal_emb]

theorem total_section (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P) (v : Fin 2) (k : I) :
    (sourceTotal k).map (graphSection s v)=RelativeActualTensor.target k := by
  ext i j
  change graphSection s v (baseMap (RelativeTarget.liftTotal k i j))=
    RelativeTarget.solution (subst RelativeTarget.baseIn (RelativeTarget.liftTotal k i j))
  rw [solution_base]
  exact section_reference_baseMap P s hs (velocity v)
    (fun i => by simp [velocity]) _

def sourceW (g : Fin 9) : Matrix (Fin 4) I Source :=
  if g=1 ∨ g=2 then RelativeMovingFrames.sourceFrame
  else if g=3 then Hframe
  else if g=4 then reflectedFrame
  else (Matrix.of (RationalAnchor.W g)).map C

def sectionIndex (g : Fin 9) : Fin 2 := if g=2 then 1 else 0

theorem graphSection_C (s : RelativeDivisor.CompatibleSource) (v : Fin 2) (q : Rat) :
    graphSection s v (C q)=C q := by
  change (substAlgHom (hasSubst_of_constantCoeff_zero
    (RelativeSourceSections.sectionVar_mark s (velocity v)))) (C q)=C q
  exact (substAlgHom (hasSubst_of_constantCoeff_zero
    (RelativeSourceSections.sectionVar_mark s (velocity v)))).commutes q

theorem W_section (s : RelativeDivisor.CompatibleSource) (g : Fin 9) :
    (sourceW g).map (graphSection s (sectionIndex g))=W s g := by
  fin_cases g <;>
    simp [sourceW,sectionIndex,W,RelativeMovingFrames.physicalFrame,fixed,
      Matrix.map_map,graphSection_C]

def sourceY (g : Fin 9) (k : Fin 4) : M Source :=
  ∑ l : I,sourceW g k l •
    (if mode g=0 then sourceTotal l
     else if mode g=1 then fun i j => sourceTotal j l i
     else fun i j => sourceTotal j i l)

theorem sourceY_section (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P) (g : Fin 9) (k : Fin 4) :
    (sourceY g k).map (graphSection s (sectionIndex g))=targetY s g k := by
  have hW (a : Fin 4) (b : I) :
      graphSection s (sectionIndex g) (sourceW g a b)=W s g a b :=
    congrFun (congrFun (W_section s g) a) b
  have hT (l i j : I) :
      graphSection s (sectionIndex g) (sourceTotal l i j)=RelativeActualTensor.target l i j :=
    congrFun (congrFun (total_section P s hs (sectionIndex g) l) i) j
  ext i j
  simp only [sourceY,targetY,RelativePhysicalError.combine,RelativePhysicalError.permute,
    Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum,map_mul,hW]
  apply Finset.sum_congr rfl
  intro l _
  split <;> try split <;> rw [hT]

def physicalTotal (k : I) : M RelativeSourceSubstitution.K :=
  Receiving.sliceChange (Receiving.total RelativeTargetBinding.referenceSource) k

def fieldY (g : Fin 9) (k : Fin 4) : M RelativeSourceSubstitution.K :=
  ∑ l : I,ctx.emb (sourceW g k l) •
    (if mode g=0 then physicalTotal l
     else if mode g=1 then fun i j => physicalTotal j l i
     else fun i j => physicalTotal j i l)

theorem sourceY_emb (g : Fin 9) (k : Fin 4) :
    (sourceY g k).map ctx.emb=fieldY g k := by
  have hT (l i j : I) :
      ctx.emb (sourceTotal l i j)=physicalTotal l i j :=
    congrFun (congrFun (sourceTotal_emb l) i) j
  ext i j
  simp only [sourceY,fieldY,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,map_sum,map_mul]
  apply Finset.sum_congr rfl
  intro l _
  split <;> try split <;> rw [hT]

/-- Regularity of the normalized varying target on the actual
source. Its determinant is a unit from the same marked target
reference used in the physical group, not a second reference. -/
theorem sourceY_mark (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) (k : Fin 4) :
    (sourceY g k).map constantCoeff=(RationalAnchor.group g).Y k := by
  ext i j
  have h := congrFun (congrFun (sourceY_section P s hs g k) i) j
  have hm := congrArg constantCoeff h
  rw [show constantCoeff (graphSection s (sectionIndex g) (sourceY g k i j))=
    constantCoeff (sourceY g k i j) from
      RelativeSourceSections.section_mark s _ _] at hm
  exact hm.trans (congrFun (congrFun (targetY_mark s g k e he) i) j)

def sourceY_unit (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) : IsUnit (sourceY g 0) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_constantCoeff.mpr
  rw [← RingHom.map_det,sourceY_mark P s hs e he]
  have h := Matrix.ext (fun i j => (RationalAnchor.reference_inverses g i j).1)
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_mul_isUnit_right (show IsUnit
    ((RationalAnchor.group g).Yinv*(RationalAnchor.group g).Y 0) by rw [h]; exact isUnit_one))

def sourceA (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) (k : Fin 4) : M Source :=
  sourceY g k*(↑(sourceY_unit P s hs e he g).unit⁻¹ : M Source)

theorem sourceA_binding (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) (k : Fin 4) :
    sourceA P s hs e he g k*sourceY g 0=sourceY g k := by
  unfold sourceA
  rw [← (sourceY_unit P s hs e he g).unit_spec,Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]

theorem sourceA_section (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) (k : Fin 4) :
    (sourceA P s hs e he g k).map (graphSection s (sectionIndex g))=
      ActualGroupData.A s e he g k := by
  have h := congrArg (fun A : M Source => A.map (graphSection s (sectionIndex g)))
    (sourceA_binding P s hs e he g k)
  rw [Matrix.map_mul,sourceY_section P s hs,sourceY_section P s hs] at h
  let v := (targetY_unit s g e he).unit
  have hv : (v : M Hull)=targetY s g 0 := (targetY_unit s g e he).unit_spec
  rw [← hv] at h
  have hh := congrArg (fun A : M Hull => A*(↑v⁻¹ : M Hull)) h
  simpa [Matrix.mul_assoc,Units.mul_inv,ActualGroupData.A,v] using hh

theorem fieldY_unit (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) : IsUnit (fieldY g 0) := by
  rw [← sourceY_emb]
  simpa only [RingHom.mapMatrix_apply] using
    (sourceY_unit P s hs e he g).map (RingHom.mapMatrix ctx.emb)

theorem sourceA_emb (P : PType) (s : RelativeDivisor.CompatibleSource)
    (hs : s.a=RelativeSourceSubstitution.a P)
    (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=RelativeParameter.parameter*e i)
    (g : Fin 9) (k : Fin 4) :
    (sourceA P s hs e he g k).map ctx.emb=fieldY g k*Receiving.inv (fieldY g 0) := by
  have h := congrArg (fun A : M Source => A.map ctx.emb)
    (sourceA_binding P s hs e he g k)
  rw [Matrix.map_mul,sourceY_emb,sourceY_emb] at h
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp (fieldY_unit P s hs e he g)).ne_zero
  have hh := congrArg (fun A : M RelativeSourceSubstitution.K =>
    A*Receiving.inv (fieldY g 0)) h
  simpa [Matrix.mul_assoc,Receiving.inv_right _ hd] using hh

end
end Brent.Paper2.Residual.ActualTargetBinding
