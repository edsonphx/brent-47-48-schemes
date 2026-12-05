import Brent.Paper2.Residual.RelativeSourceSubstitution
import Brent.Paper2.Residual.RelativeSourceRank
import Brent.Paper2.Residual.RelativeReferenceLift
import Brent.Paper2.Residual.ActualAnchorVertical
import Brent.Paper2.Residual.RelativeVerticalRank

/-! Identify the completed compatible source with the actual divisor,
and lift the source as a ring (not merely as a collection of matrices).
This keeps every exact graph relation and common-modulus identity
valid under the two moving reference specializations. -/
namespace Brent.Paper2.Residual.RelativeSourceSections
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart (Free Aug Vars PS coordinates chart)
open RelativePivotHull (Hull HullVars Divisor project divisor)
open RelativeDivisor (CompatibleSource freeMap freeMap_bijective)
open RelativeReferenceLift
open Ambient.NormalSlice Ambient.NormalCoefficients
open Spectral.GraphFamilyMembership (includeVar include_zero restrict_substitution restrict_include)

abbrev Source := RelativeSourceSubstitution.Source

/-- The first six independent variables and the three genuine vertical
physical observables give the block triangular differential test. -/
noncomputable def observable (j : Free) : PS :=
  match j with
  | Sum.inl i => RelativeTarget.baseIn i
  | Sum.inr i =>
    let n := ActualAnchor.verticalRows i
    RelativePairChart.pair C RelativeAugmentedChart.x 0
      (Fin.ofNat 8 (n.val/64)) (Fin.ofNat 8 (n.val/8)) (Fin.ofNat 8 n.val)

noncomputable def verticalJac (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx) :
    Matrix (Fin 3) (Fin 3) Rat :=
  fun i j => coeff (Finsupp.single (Sum.inr j : Free) 1)
    (RelativeSourceSubstitution.hom P (observable (Sum.inr i)))

theorem observable_jac_unit
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hv : IsUnit (verticalJac P).det) :
    IsUnit (Spectral.GraphFamilyMembership.jac
      (fun i => subst (RelativeSourceSubstitution.a P) (observable i))).det := by
  let J := Spectral.GraphFamilyMembership.jac
    (fun i => subst (RelativeSourceSubstitution.a P) (observable i))
  have hJ : J=Matrix.fromBlocks (1 : Matrix (Fin 6) (Fin 6) Rat)
      (0 : Matrix (Fin 6) (Fin 3) Rat)
      (J.submatrix Sum.inr Sum.inl) (verticalJac P) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · change coeff (Finsupp.single (Sum.inl j : Free) 1)
        (RelativeSourceSubstitution.hom P (RelativeTarget.baseIn i))=_
      rw [RelativeSourceSubstitution.hom_baseIn]
      simp [RelativeSourceSubstitution.baseIn,Matrix.fromBlocks,Matrix.one_apply,
        coeff_X,Finsupp.single_left_inj one_ne_zero,eq_comm]
    · change coeff (Finsupp.single (Sum.inr j : Free) 1)
        (RelativeSourceSubstitution.hom P (RelativeTarget.baseIn i))=_
      rw [RelativeSourceSubstitution.hom_baseIn]
      simp [RelativeSourceSubstitution.baseIn,Matrix.fromBlocks,
        coeff_X,Finsupp.single_left_inj one_ne_zero]
    · rfl
    · rfl
  change IsUnit J.det
  rw [hJ,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  exact hv

/-- Exact rational-to-modular binding is required for the actual
vertical differential, rather than a detached modular minor. -/
theorem vertical_unit_of_binding
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hb : ∀ i j, RationalReduction.good (p:=3943) (verticalJac P i j) ∧
      RationalReduction.red (p:=3943) (verticalJac P i j)=
        ActualAnchor.verticalMinorF i j) :
    IsUnit (verticalJac P).det := by
  letI : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
  apply (RationalReduction.det_nonzero_of_binding _ _ hb _).isUnit
  rw [ActualAnchor.vertical_minor_mod]
  decide

noncomputable def compatible
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (hT : ∀ i : Fin 256,
      let k := Fin.ofNat 8 (i.val/32)
      let j := Fin.ofNat 32 i.val
      (P.T 0 k+P.T 1 k) (Spectral.TransferJacobian.row j)
        (Spectral.TransferJacobian.col (RationalAnchor.parity k) j)=
        RelativeSourceSubstitution.ctx.emb
          (RelativeSourceSubstitution.baseMap (RelativeTarget.packed i)))
    (hR : Geometry.ActualReceiverMinor.minor (RelativeTransport.full (P.T 0))=0)
    (hv : IsUnit (verticalJac P).det) : CompatibleSource :=
  RelativeSourceRank.ofObservables (RelativeSourceSubstitution.a P)
    (RelativeSourceSubstitution.a_centered P)
    (RelativeSourceSubstitution.totals P hT)
    (RelativeSourceSubstitution.rankFour P hR)
    observable (observable_jac_unit P hv)

noncomputable def iso (s : CompatibleSource) : Divisor ≃+* Source :=
  RingEquiv.ofBijective (freeMap s) (freeMap_bijective s)

theorem iso_X (s : CompatibleSource) (i : Free) :
    iso s (X i)=s.a (Sum.inl i) :=
  substAlgHom_X (hasSubst_of_constantCoeff_zero
    (fun j : Free => s.centered (Sum.inl j))) i

theorem iso_mark (s : CompatibleSource) (p : Divisor) :
    constantCoeff (iso s p)=constantCoeff p := by
  let a := fun i : Free => s.a (Sum.inl i)
  have ha : ∀ i, constantCoeff (a i)=0 := fun i => s.centered _
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero ha) ha
    (show constantCoeff (p-C (constantCoeff p))=0 by simp)
  rw [subst_sub (hasSubst_of_constantCoeff_zero ha),map_sub,
    subst_C (hasSubst_of_constantCoeff_zero ha)] at h
  exact sub_eq_zero.mp (by simpa [iso,freeMap,a] using h)

theorem iso_symm_mark (s : CompatibleSource) (p : Source) :
    constantCoeff ((iso s).symm p)=constantCoeff p := by
  simpa using (iso_mark s ((iso s).symm p)).symm

/-- A centered substitution into the hull whose restriction is the
inverse of the compatible-source isomorphism. Choosing the normal
velocities does not change the divisor or any source identity. -/
noncomputable def sectionVar (s : CompatibleSource) (v : Free → Rat)
    (i : Free) : Hull :=
  liftWithJet ((iso s).symm (X i)) (v i)

theorem sectionVar_mark (s : CompatibleSource) (v : Free → Rat) (i : Free) :
    constantCoeff (sectionVar s v i)=0 := by
  rw [sectionVar,liftWithJet_mark,iso_symm_mark,constantCoeff_X]

noncomputable def sectionMap (s : CompatibleSource) (v : Free → Rat) :
    Source →+* Hull :=
  (substAlgHom (hasSubst_of_constantCoeff_zero (sectionVar_mark s v))).toRingHom

theorem section_X (s : CompatibleSource) (v : Free → Rat) (i : Free) :
    sectionMap s v (X i)=sectionVar s v i :=
  substAlgHom_X (hasSubst_of_constantCoeff_zero (sectionVar_mark s v)) i

theorem section_snd (s : CompatibleSource) (v : Free → Rat) (i : Free) :
    (RelativeNormal.hullJet (sectionMap s v (X i))).snd=v i := by
  rw [section_X,sectionVar,liftWithJet_snd]

theorem section_mark (s : CompatibleSource) (v : Free → Rat) (p : Source) :
    constantCoeff (sectionMap s v p)=constantCoeff p := by
  have ha := sectionVar_mark s v
  have h := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (show constantCoeff (p-C (constantCoeff p))=0 by simp)
  rw [subst_sub (hasSubst_of_constantCoeff_zero ha),map_sub,
    subst_C (hasSubst_of_constantCoeff_zero ha)] at h
  exact sub_eq_zero.mp (by simpa [sectionMap] using h)

/-- Restriction of each source variable is exactly its coordinate
on the identified divisor, independent of the normal velocity. -/
theorem section_restrict_X (s : CompatibleSource) (v : Free → Rat) (i : Free) :
    divisor (sectionMap s v (X i))=(iso s).symm (X i) := by
  rw [section_X,sectionVar,restrict_liftWithJet]

/-- The normalized reference graph is varied only in the vertical
variables. These six reference base coordinates agree literally
with those of the actual hull, not just at the marked point. -/
theorem section_base
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (s : CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (v : Free → Rat) (hv : ∀ i : Fin 6, v (Sum.inl i)=0) (i : Fin 6) :
    sectionMap s v (X (Sum.inl i))=
      RelativeTarget.solution (RelativeTarget.baseIn i) := by
  have hi : (iso s).symm (X (Sum.inl i))=X (Sum.inl i) := by
    apply (iso s).injective
    rw [RingEquiv.apply_symm_apply,iso_X,hs]
    rfl
  rw [section_X,sectionVar,hi,hv]
  have hsol : RelativeTarget.solution (RelativeTarget.baseIn i)=
      X (Sum.inl (Sum.inl i) : HullVars) :=
    RelativePivotHull.solution_free RelativeTarget.target RelativeTarget.target_mark
      RelativeTarget.target_normal (Sum.inl i)
  have hl : lift (X (Sum.inl i))=X (Sum.inl (Sum.inl i) : HullVars) := by
    simp [lift,sourceEmbedding,rename_X]
  have hj : (RelativeNormal.hullJet (lift (X (Sum.inl i)))).snd=0 := by
    rw [hl,← hsol,RelativeNormal.hullJet_solution]
    simp [RelativeTarget.baseIn,RelativeNormal.ambientJet,
      RelativeNormal.ambientDirection]
  rw [liftWithJet, hj,sub_self,map_zero,mul_zero,add_zero,hl,hsol]

/-- The inverse of the free-coordinate substitution is itself a
centered substitution, with no continuity assumption on arbitrary
ring homomorphisms. -/
theorem inverse_subst (s : CompatibleSource) (p : Source) :
    subst (fun i : Free => (iso s).symm (X i)) p=(iso s).symm p := by
  have hz : ∀ i : Free, constantCoeff ((iso s).symm (X i))=0 := by
    intro i
    rw [iso_symm_mark,constantCoeff_X]
  apply (iso s).injective
  rw [RingEquiv.apply_symm_apply]
  change subst (fun i : Free => s.a (Sum.inl i))
    (subst (fun i : Free => (iso s).symm (X i)) p)=p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hz)
    (hasSubst_of_constantCoeff_zero (fun i : Free => s.centered (Sum.inl i)))]
  have he : (fun i : Free => subst (fun j : Free => s.a (Sum.inl j))
      ((iso s).symm (X i)))=X := by
    funext i
    exact (iso s).apply_symm_apply (X i)
  rw [he,subst_self,id_eq]

theorem section_restrict (s : CompatibleSource) (v : Free → Rat) (p : Source) :
    divisor (sectionMap s v p)=(iso s).symm p := by
  change restrict (subst (sectionVar s v) p)=_
  rw [restrict_substitution _ (sectionVar_mark s v)]
  have h : (fun i : Free => restrict (sectionVar s v i))=
      fun i => (iso s).symm (X i) := by
    funext i
    exact restrict_liftWithJet _ _
  rw [h,inverse_subst]

theorem section_reference_baseMap
    (P : RelativeCenteredPair.RegularPair RelativeSourceSubstitution.ctx)
    (s : CompatibleSource) (hs : s.a=RelativeSourceSubstitution.a P)
    (v : Free → Rat) (hv : ∀ i : Fin 6, v (Sum.inl i)=0)
    (p : RelativeTarget.BaseRing) :
    sectionMap s v (RelativeSourceSubstitution.baseMap p)=
      subst (fun i : Fin 6 => X (Sum.inl (Sum.inl i) : HullVars)) p := by
  change subst (sectionVar s v)
    (subst RelativeSourceSubstitution.baseIn p)=_
  rw [subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero RelativeSourceSubstitution.baseIn_zero)
    (hasSubst_of_constantCoeff_zero (sectionVar_mark s v))]
  congr 1
  funext i
  change sectionMap s v (X (Sum.inl i))=_
  rw [section_base P s hs v hv,RelativeTarget.baseIn]
  exact RelativePivotHull.solution_free RelativeTarget.target
    RelativeTarget.target_mark RelativeTarget.target_normal (Sum.inl i)

/-- The two reference sections have precisely one unit difference
in the independent moving graph coordinate. Their entire source
identities survive, because both lifts are ring homomorphisms. -/
noncomputable def velocity (i : Fin 2) : Free → Rat :=
  fun j => if j=Sum.inr (0 : Fin 3) then (i.val : Rat) else 0

noncomputable def graphSection (s : CompatibleSource) (i : Fin 2) : Source →+* Hull :=
  sectionMap s (velocity i)

theorem graphSections_same_divisor (s : CompatibleSource) (p : Source) :
    divisor (graphSection s 0 p)=divisor (graphSection s 1 p) := by
  simp [graphSection,section_restrict]

theorem graphSections_z_velocity (s : CompatibleSource) :
    (RelativeNormal.hullJet (graphSection s 1 (X (Sum.inr (0 : Fin 3))))).snd-
    (RelativeNormal.hullJet (graphSection s 0 (X (Sum.inr (0 : Fin 3))))).snd=1 := by
  rw [graphSection,graphSection,section_snd,section_snd]
  norm_num [velocity]

/-- The two successive coordinate restrictions are literally the
single restriction killing all 173 augmented normal coordinates. -/
theorem divisor_project (p : PS) :
    divisor (project p)=restrict p := by
  ext m
  change coeff m (killCompl (sourceEmbedding (σ:=Free) (ν:=Fin 1))
    (killCompl RelativePivotHull.keep p))=coeff m
      (killCompl (sourceEmbedding (σ:=Free) (ν:=Aug)) p)
  rw [coeff_killCompl,coeff_killCompl,coeff_killCompl,
    ← Finsupp.embDomain_trans_apply]
  rfl

/-- The actual hull specialization on the divisor, transported to
the compatible source, equals the original physical substitution
on every formal series, not only on its coordinate functions. -/
theorem source_pullback (s : CompatibleSource) (p : PS) :
    iso s (divisor (RelativeTarget.solution p))=subst s.a p := by
  let E := chart RelativeTarget.target RelativeTarget.target_mark
    RelativeTarget.target_normal
  let q := E.symm p
  change iso s (divisor (project q))=subst s.a p
  rw [divisor_project]
  change freeMap s (restrict q)=_
  rw [← RelativeDivisor.subst_b]
  have h := subst_comp_subst_apply
    (hasSubst_of_constantCoeff_zero
      (RelativeAugmentedChart.coordinates_mark RelativeTarget.target
        RelativeTarget.target_mark))
    (hasSubst_of_constantCoeff_zero s.centered) q
  change subst s.a (E q)=subst (RelativeDivisor.b s) q at h
  rw [show E q=p from E.apply_symm_apply p] at h
  exact h.symm

theorem section_pullback (s : CompatibleSource) (v : Free → Rat) (p : PS) :
    divisor (sectionMap s v (subst s.a p))=
      divisor (RelativeTarget.solution p) := by
  rw [section_restrict,← source_pullback,RingEquiv.symm_apply_apply]

/-! Actual vertical rank, with precisely the source compatibility
input already required by the principal pair. No differential
hypothesis is passed to the compatible-source constructor. -/
section ActualSource
open Nonlinear
open RelativeReceivingRoot (actualSource actualInput)

def AggregateCompatible : Prop :=
  ∀ (g : Fin 2) (i j : Fin 8),
    Commute (Receiving.aggregate actualSource actualInput g i*
      Receiving.inv (RelativeCommuteTransport.oldReference g))
      (Receiving.aggregate actualSource actualInput g j*
        Receiving.inv (RelativeCommuteTransport.oldReference g))

variable (hc : AggregateCompatible)

theorem actual_vertical_binding :
    verticalJac (RelativeActualPair.actualPair hc)=
      RelativeVerticalRank.chartVerticalJac hc := rfl

theorem actual_vertical_unit :
    IsUnit (verticalJac (RelativeActualPair.actualPair hc)).det := by
  rw [actual_vertical_binding]
  exact RelativeVerticalRank.chartVerticalJac_unit hc

noncomputable def actualCompatible : CompatibleSource :=
  compatible (RelativeActualPair.actualPair hc)
    RelativeTargetBinding.packed_total RelativeFrameAt.actual_minor_zero
    (actual_vertical_unit hc)

theorem actualCompatible_binding :
    (actualCompatible hc).a=
      RelativeSourceSubstitution.a (RelativeActualPair.actualPair hc) := rfl

end ActualSource

end Brent.Paper2.Residual.RelativeSourceSections


