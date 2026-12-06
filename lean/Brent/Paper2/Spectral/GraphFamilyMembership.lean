import Brent.Paper2.Spectral.RelativeIdeal
import Brent.Paper2.Spectral.CoefficientDescent

/-! Straighten a recovered invariant-graph family inside its
ambient transfer space. The 18 graph coordinates and the 46
selected equations are complementary because the graph has a
regular recovery map and the selected pivot matrix is a unit.

Unlike assuming a normal-coordinate chart, this constructs the
chart by adjoining the actual selected transfer directions to the
graph family. Membership in the selected ideal is then exact.
The statement works also with additional target parameters. -/
namespace Brent.Paper2.Spectral.GraphFamilyMembership
open MvPowerSeries Brent.Formal Ambient.NormalSlice
open scoped BigOperators

variable {K σ ν ι : Type*} [Field K]
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  [DecidableEq ι]

abbrev V (σ ν : Type*) := σ ⊕ ν
abbrev PS (τ : Type*) := MvPowerSeries τ K

noncomputable def includeVar (i : σ) : PS (V σ ν) := X (Sum.inl i)

theorem include_zero (i : σ) :
    constantCoeff (includeVar (K:=K) (ν:=ν) i)=0 := constantCoeff_X _

theorem restrict_include (i : σ) :
    restrict (includeVar (K:=K) (ν:=ν) i)=X i := by
  exact killCompl_X sourceEmbedding i

theorem restrict_normal (i : ν) :
    restrict (X (Sum.inr i) : PS (V σ ν))=0 := by
  apply killCompl_X_eq_zero
  rintro ⟨j,h⟩
  cases h

theorem restrict_constant (f : PS (V σ ν)) :
    constantCoeff (restrict f)=constantCoeff f := by
  simp only [← coeff_zero_eq_constantCoeff_apply,restrict,
    RingHom.coe_coe,coeff_killCompl,Finsupp.embDomain_zero]

/-- Centered substitutions commute with restriction to the normal
zero slice, proved coefficientwise with the exact substitution
formula. -/
theorem restrict_substitution {τ : Type*} [Fintype τ]
    (a : τ → PS (V σ ν)) (ha : ∀ i, constantCoeff (a i)=0)
    (f : PS τ) :
    restrict (subst a f)=subst (fun i => restrict (a i)) f := by
  have hb : ∀ i, constantCoeff (restrict (a i))=0 := fun i =>
    (restrict_constant (a i)).trans (ha i)
  ext m
  change coeff m (killCompl sourceEmbedding (subst a f))=_
  rw [coeff_killCompl,coeff_subst (hasSubst_of_constantCoeff_zero ha),
    coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  apply congrArg finsum
  funext d
  have hp : restrict (d.prod (fun i e => a i^e))=
      d.prod (fun i e => restrict (a i)^e) := by
    simp [Finsupp.prod,map_prod,map_pow]
  rw [← hp]
  rfl

noncomputable def extend (family : V σ ν → PS σ)
    (C : Matrix (V σ ν) ν K) (i : V σ ν) : PS (V σ ν) :=
  subst includeVar (family i)+∑ j : ν, C i j • X (Sum.inr j)

theorem extend_zero (family : V σ ν → PS σ)
    (C : Matrix (V σ ν) ν K) (hf : ∀ i, constantCoeff (family i)=0) :
    ∀ i, constantCoeff (extend family C i)=0 := by
  intro i
  have h := constantCoeff_subst_eq_zero
    (hasSubst_of_constantCoeff_zero (include_zero (K:=K) (ν:=ν)))
    (include_zero (K:=K) (ν:=ν)) (hf i)
  simp [extend,h,map_sum,map_smul,constantCoeff_X]

theorem extend_restrict (family : V σ ν → PS σ)
    (C : Matrix (V σ ν) ν K) (i : V σ ν) :
    restrict (extend family C i)=family i := by
  rw [extend,map_add,restrict_substitution _ include_zero]
  simp only [restrict_include,subst_self,id_eq,map_sum,map_smul,restrict_normal,
    smul_zero,Finset.sum_const_zero,add_zero]

noncomputable def jac {τ κ : Type*} (f : κ → PS τ) : Matrix κ τ K :=
  fun i j => coeff (Finsupp.single j 1) (f i)

theorem include_source_jet (i j : σ) :
    coeff (Finsupp.single (Sum.inl j : V σ ν) 1) (includeVar (K:=K) i)=
      if i=j then 1 else 0 := by
  by_cases h : i=j
  · subst j; simp [includeVar,coeff_X]
  · simp [includeVar,coeff_X,Finsupp.single_left_inj one_ne_zero,h,Ne.symm h]

theorem include_normal_jet (i : σ) (j : ν) :
    coeff (Finsupp.single (Sum.inr j : V σ ν) 1) (includeVar (K:=K) i)=0 := by
  simp [includeVar,coeff_X,Finsupp.single_left_inj one_ne_zero]

theorem extend_source_jet (family : V σ ν → PS σ)
    (C : Matrix (V σ ν) ν K) (i : V σ ν) (j : σ) :
    linPart (extend family C) i (Sum.inl j)=jac family i j := by
  unfold linPart extend jac
  rw [map_add,coeff_single_subst include_zero]
  simp only [include_source_jet,map_sum,map_smul,smul_eq_mul,coeff_X,
    Finsupp.single_left_inj one_ne_zero,Sum.inl_ne_inr,if_false,mul_zero,
    Finset.sum_const_zero,add_zero]
  simp [mul_ite]

theorem extend_normal_jet (family : V σ ν → PS σ)
    (C : Matrix (V σ ν) ν K) (i : V σ ν) (j : ν) :
    linPart (extend family C) i (Sum.inr j)=C i j := by
  unfold linPart extend
  rw [map_add,coeff_single_subst include_zero]
  simp only [include_normal_jet,mul_zero,Finset.sum_const_zero,zero_add,
    map_sum,map_smul,smul_eq_mul,coeff_X,Finsupp.single_left_inj one_ne_zero,
    Sum.inr.injEq]
  simp [mul_ite,eq_comm]

theorem linear_family_recovery (family : V σ ν → PS σ)
    (recover : σ → PS (V σ ν))
    (hf : ∀ i, constantCoeff (family i)=0)
    (hr : ∀ i, subst family (recover i)=X i) :
    jac recover*jac family=1 := by
  ext i j
  have h := congrArg (coeff (Finsupp.single j 1)) (hr i)
  rw [coeff_single_subst hf] at h
  simpa [jac,Matrix.mul_apply,Matrix.one_apply,coeff_X,
    Finsupp.single_left_inj one_ne_zero,eq_comm] using h

theorem linear_family_zero (family : V σ ν → PS σ)
    (f : ι → PS (V σ ν))
    (hf : ∀ i, constantCoeff (family i)=0)
    (hz : ∀ i, subst family (f i)=0) :
    jac f*jac family=0 := by
  ext i j
  have h := congrArg (coeff (Finsupp.single j 1)) (hz i)
  rw [coeff_single_subst hf] at h
  simpa [jac,Matrix.mul_apply] using h

/-- The appended selected pivot directions are complementary to the
recovered family directions. This is a linear-algebra consequence
of the actual selected Jacobian, not a new full-rank assumption. -/
theorem extend_linear_unit
    (family : V σ ν → PS σ) (recover : σ → PS (V σ ν))
    (f : ι → PS (V σ ν)) (sel : ν → ι)
    (C : Matrix (V σ ν) ν K)
    (hf : ∀ i, constantCoeff (family i)=0)
    (hr : ∀ i, subst family (recover i)=X i)
    (hz : ∀ i, subst family (f i)=0)
    (hp : IsUnit (((jac f).submatrix sel id)*C).det) :
    IsUnit (linPart (extend family C)) := by
  let A := jac family
  let B := jac recover
  let D := (jac f).submatrix sel id
  have hBA : B*A=1 := linear_family_recovery family recover hf hr
  have hDA : D*A=0 := by
    have h := linear_family_zero family f hf hz
    ext i j
    exact congrFun (congrFun h (sel i)) j
  have hk (v : V σ ν → K)
      (hv : (linPart (extend family C)).mulVec v=0) : v=0 := by
    let u : σ → K := fun i => v (Sum.inl i)
    let w : ν → K := fun j => v (Sum.inr j)
    have hsum : A.mulVec u+C.mulVec w=0 := by
      have he : (linPart (extend family C)).mulVec v=A.mulVec u+C.mulVec w := by
        funext i
        simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
          extend_source_jet,extend_normal_jet,A,u,w]
      rwa [he] at hv
    have h := congrArg D.mulVec hsum
    rw [Matrix.mulVec_add,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
      hDA,Matrix.zero_mulVec,zero_add,Matrix.mulVec_zero] at h
    have hw : w=0 := Closure.mulVec_zero_of_unit_det _ hp _ h
    have hu : A.mulVec u=0 := by simpa [hw] using hsum
    have hu' := congrArg B.mulVec hu
    rw [← Matrix.mulVec_mulVec,hBA,Matrix.one_mulVec,Matrix.mulVec_zero] at hu'
    funext i
    cases i with
    | inl i => exact congrFun hu' i
    | inr j => exact congrFun hw j
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y h
  apply sub_eq_zero.mp
  apply hk
  rw [Matrix.mulVec_sub,h,sub_self]

theorem extend_residual_normalJac
    (family : V σ ν → PS σ) (C : Matrix (V σ ν) ν K)
    (hf : ∀ i, constantCoeff (family i)=0)
    (f : ι → PS (V σ ν)) :
    RelativeIdeal.normalJac (fun i => subst (extend family C) (f i))=jac f*C := by
  ext i j
  unfold RelativeIdeal.normalJac
  rw [coeff_single_subst (extend_zero family C hf)]
  simp [jac,Matrix.mul_apply,linPart,extend_normal_jet]

/-- All equations belong to the ideal of the selected equations in
the original transfer coordinates. The coefficient identity uses the
original chosen normal columns C, with no change-of-frame ambiguity. -/
theorem exact_membership
    (family : V σ ν → PS σ) (recover : σ → PS (V σ ν))
    (f : ι → PS (V σ ν)) (sel : ν → ι)
    (C : Matrix (V σ ν) ν K)
    (hf : ∀ i, constantCoeff (family i)=0)
    (hr : ∀ i, subst family (recover i)=X i)
    (hz : ∀ i, subst family (f i)=0)
    (hp : IsUnit (((jac f).submatrix sel id)*C).det) :
    ∃ L : Matrix ι ν (PS (V σ ν)),
      f=L.mulVec (f ∘ sel) ∧
      L.map constantCoeff*(((jac f).submatrix sel id)*C)=jac f*C := by
  classical
  let a := extend family C
  have ha := extend_zero family C hf
  let ψ := (substAlgHom (hasSubst_of_constantCoeff_zero ha)).toRingHom
  have hbij : Function.Bijective ψ :=
    subst_bijective ha (extend_linear_unit family recover f sel C hf hr hz hp)
  let E := RingEquiv.ofBijective ψ hbij
  let F : ι → PS (V σ ν) := fun i => E (f i)
  have hF : ∀ i, restrict (F i)=0 := by
    intro i
    change restrict (subst a (f i))=0
    rw [restrict_substitution a ha]
    have he : (fun i => restrict (a i))=family := funext (extend_restrict family C)
    rw [he,hz]
  have hJ : RelativeIdeal.normalJac F=jac f*C :=
    extend_residual_normalJac family C hf f
  have hP : (RelativeIdeal.normalJac F).submatrix sel id=
      ((jac f).submatrix sel id)*C := by
    rw [hJ]
    rfl
  obtain ⟨L,hL,hmark⟩ := RelativeIdeal.exact_membership F sel hF
    (by rw [hP]; exact hp)
  have hpres (p : PS (V σ ν)) : constantCoeff (E p)=constantCoeff p := by
    change constantCoeff (subst a p)=constantCoeff p
    have h := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
      (show constantCoeff (p-MvPowerSeries.C (constantCoeff p))=0 by simp)
    rw [subst_sub (hasSubst_of_constantCoeff_zero ha),map_sub,
      subst_C (hasSubst_of_constantCoeff_zero ha)] at h
    simpa using sub_eq_zero.mp h
  have hinv (p : PS (V σ ν)) : constantCoeff (E.symm p)=constantCoeff p := by
    simpa using (hpres (E.symm p)).symm
  refine ⟨L.map E.symm,?_,?_⟩
  · funext i
    have h := congrArg E.symm (congrFun hL i)
    simpa [F,Matrix.mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,
      map_sum,map_mul] using h
  · have hm : (L.map E.symm).map constantCoeff=L.map constantCoeff := by
      ext i j
      exact hinv (L i j)
    rw [hm,← hP, hmark,hJ]

end Brent.Paper2.Spectral.GraphFamilyMembership
