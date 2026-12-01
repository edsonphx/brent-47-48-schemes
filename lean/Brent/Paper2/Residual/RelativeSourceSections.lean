import Brent.Paper2.Residual.RelativeSourceSubstitution
import Brent.Paper2.Residual.RelativeSourceRank
import Brent.Paper2.Residual.RelativeReferenceLift
import Brent.Paper2.Residual.ActualAnchorVertical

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
  local instance : Fact (Nat.Prime 3943) := ⟨by decide⟩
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

end Brent.Paper2.Residual.RelativeSourceSections
