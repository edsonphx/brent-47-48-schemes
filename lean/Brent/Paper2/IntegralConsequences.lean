import Brent.Paper2.Integral
import Brent.Paper2.DPS48Closure

/-! All-orders coefficientwise descent for the original Brent formal equations.
The target here is the centered series quotient, not yet the adic completion
of the localized integral coordinate algebra. No new large arithmetic check
is needed. This independent module requires a targeted kernel build. -/
namespace Brent.Paper2.IntegralConsequences

open MvPowerSeries Brent.Formal Brent.Paper2.Formal
attribute [local instance] Classical.propDecidable

section Chart
variable {A : Type} [CommRing A] [Nontrivial A]
  (q : Decomposition A Vertex Term48) (hq : q.Solves)
  {n : Nat} (col : Fin n → V48) (hcol : Function.Injective col)
  (eqn : Fin n → E48)

/-- Keep the free coordinates in the actual centered Brent quotient. -/
noncomputable def freeLift : MvPowerSeries (Free col) A →ₐ[A] AhatAt q :=
  (Ideal.Quotient.mkₐ A (idealAt q)).comp
    ((substAlgHom (hasSubst_of_constantCoeff_zero
      (constantCoeff_newCoord q hq col hcol eqn))).comp (rename (freeEmb col)))

/-- Killing the selected normal variables does not change the image in
the actual quotient. This is an ideal statement, not a finite-jet test. -/
theorem freeLift_restrict (p : MvPowerSeries V48 A) :
    freeLift q hq col hcol eqn (killCompl (freeEmb col) p) =
      Ideal.Quotient.mk (idealAt q) (subst (newCoord q col hcol eqn) p) := by
  classical
  let ha := hasSubst_of_constantCoeff_zero (constantCoeff_newCoord q hq col hcol eqn)
  have hk : p - rename (freeEmb col) (killCompl (freeEmb col) p) ∈
      Ideal.span (X '' (Set.range (freeEmb col))ᶜ : Set (MvPowerSeries V48 A)) := by
    rw [← ker_killCompl]
    change killCompl (freeEmb col) (p - rename (freeEmb col) (killCompl (freeEmb col) p)) = 0
    rw [map_sub, killCompl_rename_app, sub_self]
  rw [range_freeEmb_compl] at hk
  have hmap : substAlgHom ha
      (p - rename (freeEmb col) (killCompl (freeEmb col) p)) ∈ idealAt q := by
    have hm := Ideal.mem_map_of_mem (substAlgHom ha) hk
    rw [Ideal.map_span] at hm
    refine Ideal.span_le.mpr ?_ hm
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    rw [substAlgHom_X, newCoord_col]
    exact Ideal.subset_span ⟨_, rfl⟩
  rw [map_sub] at hmap
  change Ideal.Quotient.mk _ (substAlgHom ha
    (rename (freeEmb col) (killCompl (freeEmb col) p))) =
      Ideal.Quotient.mk _ (subst (newCoord q col hcol eqn) p)
  rw [Ideal.Quotient.eq, ← substAlgHom_apply ha, ← neg_mem_iff, neg_sub]
  exact hmap

theorem freeLift_surjective (hu : IsUnit (minorAt q col eqn).det) :
    Function.Surjective (freeLift q hq col hcol eqn) := by
  intro z
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨g, rfl⟩ := (newCoord_bijective_of_unit q hq col hcol eqn hu).2 p
  exact ⟨killCompl (freeEmb col) g, freeLift_restrict q hq col hcol eqn g⟩

/-- A two-sided inverse on the centered coordinate tuple is an inverse on
every series. No use of polynomial truncation at a fixed degree. -/
theorem inverse_on_series {a b : V48 → MvPowerSeries V48 A}
    (ha : ∀ x, constantCoeff (a x) = 0) (hb : ∀ x, constantCoeff (b x) = 0)
    (h : ∀ x, subst b (a x) = X x) (p : MvPowerSeries V48 A) :
    subst b (subst a p) = p := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha)
    (hasSubst_of_constantCoeff_zero hb)]
  rw [show (fun x => subst b (a x)) = (X : V48 → MvPowerSeries V48 A) from funext h,
    subst_self, id_eq]

/-- The residual series lives in the free coordinates, not the entire
2304-variable ambient series ring. -/
noncomputable def residual (b : V48 → MvPowerSeries V48 A) (e : E48) :
    MvPowerSeries (Free col) A :=
  killCompl (freeEmb col) (subst b (eqAt q e))

theorem freeLift_kills (b : V48 → MvPowerSeries V48 A)
    (hb : ∀ x, constantCoeff (b x) = 0)
    (hab : ∀ x, subst (newCoord q col hcol eqn) (b x) = X x)
    (e : E48) :
    freeLift q hq col hcol eqn (residual q col b e) = 0 := by
  rw [residual, freeLift_restrict,
    inverse_on_series hb (constantCoeff_newCoord q hq col hcol eqn) hab]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨e, rfl⟩)

/-- If every residual vanishes then the free chart is a genuine isomorphism,
not merely an embedding or a surjection. -/
noncomputable def equiv_of_residual_zero (hu : IsUnit (minorAt q col eqn).det)
    (b : V48 → MvPowerSeries V48 A)
    (hb : ∀ x, constantCoeff (b x) = 0)
    (hba : ∀ x, subst b (newCoord q col hcol eqn x) = X x)
    (hz : ∀ e, residual q col b e = 0) :
    AhatAt q ≃+* MvPowerSeries (Free col) A := by
  let t : MvPowerSeries V48 A →+* MvPowerSeries (Free col) A :=
    (killCompl (freeEmb col)).toRingHom.comp
      (substAlgHom (hasSubst_of_constantCoeff_zero hb)).toRingHom
  have ht : idealAt q ≤ RingHom.ker t := by
    apply Ideal.span_le.mpr
    rintro _ ⟨e, rfl⟩
    exact hz e
  let inv := Ideal.Quotient.lift (idealAt q) t (fun _ hx => ht hx)
  have hi (p : MvPowerSeries (Free col) A) :
      inv (freeLift q hq col hcol eqn p) = p := by
    change killCompl (freeEmb col)
      (subst b (subst (newCoord q col hcol eqn) (rename (freeEmb col) p))) = p
    rw [inverse_on_series (constantCoeff_newCoord q hq col hcol eqn) hb hba,
      killCompl_rename_app]
  exact (RingEquiv.ofBijective (freeLift q hq col hcol eqn).toRingHom
    ⟨Function.LeftInverse.injective hi, freeLift_surjective q hq col hcol eqn hu⟩).symm
end Chart

section BaseChange
variable {A B : Type} [CommRing A] [Nontrivial A] [CommRing B] [Nontrivial B]
  (f : A →+* B) (q : Decomposition A Vertex Term48)
  {n : Nat} (col : Fin n → V48) (hcol : Function.Injective col)
  (eqn : Fin n → E48)

theorem eqAt_map (e : E48) :
    MvPowerSeries.map f (eqAt q e) = eqAt (q.map f) e := by
  have hc (x : V48) : f (q.coordinates x) = (q.map f).coordinates x := by
    obtain ⟨s,m,a⟩ := x
    cases m <;> rfl
  have ht : f (matrixMultiplicationEntry A e.1 e.2.1 e.2.2) =
      matrixMultiplicationEntry B e.1 e.2.1 e.2.2 := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  simp only [eqAt, equation, map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, hc, ht]

theorem newCoord_map (x : V48) :
    MvPowerSeries.map f (newCoord q col hcol eqn x) =
      newCoord (q.map f) col hcol eqn x := by
  classical
  by_cases hx : x ∈ Set.range col
  · obtain ⟨i, rfl⟩ := hx
    rw [newCoord_col, newCoord_col, eqAt_map]
  · let y : Free col := ⟨x,hx⟩
    change MvPowerSeries.map f (newCoord q col hcol eqn y) =
      newCoord (q.map f) col hcol eqn y
    simp only [newCoord_free, MvPowerSeries.map_X]

theorem minor_unit_map (hu : IsUnit (minorAt q col eqn).det) :
    IsUnit (minorAt (q.map f) col eqn).det := by
  have hm : (minorAt q col eqn).map f = minorAt (q.map f) col eqn := by
    ext i j
    change f (q.jacobianColumn (col j) (eqn i).1 (eqn i).2.1 (eqn i).2.2) =
      (q.map f).jacobianColumn (col j) (eqn i).1 (eqn i).2.1 (eqn i).2.2
    rw [Decomposition.jacobianColumn_map]
  have hh := hu.map f
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, hm] at hh

theorem killCompl_map (p : MvPowerSeries V48 A) :
    MvPowerSeries.map f (killCompl (freeEmb col) p) =
      killCompl (freeEmb col) (MvPowerSeries.map f p) := by
  ext m
  simp only [coeff_map, coeff_killCompl]

theorem centered_map (b : V48 → MvPowerSeries V48 A)
    (hb : ∀ x, constantCoeff (b x) = 0) (x : V48) :
    constantCoeff (MvPowerSeries.map f (b x)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hb x, map_zero]

theorem residual_map (b : V48 → MvPowerSeries V48 A)
    (hb : ∀ x, constantCoeff (b x) = 0) (e : E48) :
    MvPowerSeries.map f (residual q col b e) =
      residual (q.map f) col (fun x => MvPowerSeries.map f (b x)) e := by
  rw [residual, residual, killCompl_map, map_subst_centered f hb, eqAt_map]

end BaseChange

section Descent
variable {A : Type} [CommRing A] [Nontrivial A] {K : Type} [Field K]
  (f : A →+* K) (hf : Function.Injective f)
  (q : Decomposition A Vertex Term48) (hq : q.Solves)
  {n : Nat} (col : Fin n → V48) (hcol : Function.Injective col)
  (eqn : Fin n → E48)

/-- Exact generic-fibre dimension kills ALL coefficients of the actual
integral residuals, for any coefficient ring injecting into a field. -/
theorem residuals_vanish (hu : IsUnit (minorAt q col eqn).det)
    (hd : (Fintype.card (Free col) : WithBot ℕ∞) ≤
      ringKrullDim (AhatAt (q.map f))) :
    ∃ b : V48 → MvPowerSeries V48 A,
      (∀ x, constantCoeff (b x) = 0) ∧
      (∀ x, subst (newCoord q col hcol eqn) (b x) = X x) ∧
      (∀ x, subst b (newCoord q col hcol eqn x) = X x) ∧
      (∀ e, residual q col b e = 0) := by
  classical
  have ha := constantCoeff_newCoord q hq col hcol eqn
  obtain ⟨b,hb,hab,hba⟩ := Integral.exists_centered_inverse
    (newCoord q col hcol eqn) ha (newCoord_bijective_of_unit q hq col hcol eqn hu)
  obtain ⟨_,hab'⟩ := inverse_tuple_baseChange f (newCoord q col hcol eqn) b ha hb hba hab
  rw [show (fun i => MvPowerSeries.map f (newCoord q col hcol eqn i)) =
    newCoord (q.map f) col hcol eqn from funext (newCoord_map f q col hcol eqn)] at hab'
  let g := residual q col b
  let hq' := Decomposition.solves_map f hq
  let psi := (freeLift (q.map f) hq' col hcol eqn).toRingHom
  let I : Ideal (MvPowerSeries (Free col) K) :=
    Ideal.span (Set.range fun e => MvPowerSeries.map f (g e))
  have hI : I ≤ RingHom.ker psi := by
    apply Ideal.span_le.mpr
    rintro _ ⟨e,rfl⟩
    change freeLift (q.map f) hq' col hcol eqn (MvPowerSeries.map f (g e)) = 0
    rw [show g e = residual q col b e from rfl, residual_map f q col b hb]
    exact freeLift_kills (q.map f) hq' col hcol eqn
      (fun x => MvPowerSeries.map f (b x)) (centered_map f b hb) hab' e
  let psi' := Ideal.Quotient.lift I psi (fun _ h => hI h)
  have hs : Function.Surjective psi := freeLift_surjective (q.map f) hq' col hcol eqn
    (minor_unit_map f q col eqn hu)
  have hs' : Function.Surjective psi' := Ideal.Quotient.lift_surjective_of_surjective _ _ hs
  have hd' : (Fintype.card (Free col) : WithBot ℕ∞) ≤
      ringKrullDim (MvPowerSeries (Free col) K ⧸ I) :=
    hd.trans (ringKrullDim_le_of_surjective psi' hs')
  exact ⟨b,hb,hab,hba,Integral.residuals_zero_of_generic_dimension f hf g hd'⟩

/-- The same eliminated chart works over the original coefficient ring
and under arbitrary nontrivial commutative coefficient base change. -/
theorem models_of_dimension (hu : IsUnit (minorAt q col eqn).det)
    (hd : (Fintype.card (Free col) : WithBot ℕ∞) ≤
      ringKrullDim (AhatAt (q.map f))) :
    Nonempty (AhatAt q ≃+* MvPowerSeries (Free col) A) ∧
      ∀ (B : Type) [CommRing B] [Nontrivial B] (rho : A →+* B),
        Nonempty (AhatAt (q.map rho) ≃+* MvPowerSeries (Free col) B) := by
  obtain ⟨b,hb,hab,hba,hz⟩ := residuals_vanish f hf q hq col hcol eqn hu hd
  refine ⟨⟨equiv_of_residual_zero q hq col hcol eqn hu b hb hba hz⟩,?_⟩
  intro B _ _ rho
  obtain ⟨hba',_⟩ := inverse_tuple_baseChange rho (newCoord q col hcol eqn) b
    (constantCoeff_newCoord q hq col hcol eqn) hb hba hab
  rw [show (fun i => MvPowerSeries.map rho (newCoord q col hcol eqn i)) =
    newCoord (q.map rho) col hcol eqn from funext (newCoord_map rho q col hcol eqn)] at hba'
  have hz' (e : E48) :
      residual (q.map rho) col (fun x => MvPowerSeries.map rho (b x)) e = 0 := by
    rw [← residual_map rho q col b hb e, hz e, map_zero]
  exact ⟨equiv_of_residual_zero (q.map rho) (Decomposition.solves_map rho hq)
    col hcol eqn (minor_unit_map rho q col eqn hu)
    (fun x => MvPowerSeries.map rho (b x)) (centered_map rho b hb) hba' hz'⟩
end Descent

/-! The rational lower bound is for the actual centered equations. Its
proof already follows the actual source and completion comparison. -/
theorem actual_rational_formal_lower :
    (151 : WithBot ℕ∞) ≤ ringKrullDim (AhatAt (dps48 Rat)) :=
  Geometry.MovingCoreSlice.catalogue_lower dps48_receiving_compatible

/-- Apply descent to the actual decomposition over the local integers.
The coefficient embedding and equality with the original rational mark
are explicit input obligations, not assumed axioms. This yields the
centered integral and modular formal models and all coefficient changes. -/
theorem actual_models_of_embedding
    (f : Integral.R0 →+* Rat) (hf : Function.Injective f)
    (hmark : Integral.dpsR0.map f = dps48 Rat) :
    Nonempty (AhatAt Integral.dpsR0 ≃+* MvPowerSeries (Fin 151) Integral.R0) ∧
      ∀ (B : Type) [CommRing B] [Nontrivial B] (rho : Integral.R0 →+* B),
        Nonempty (AhatAt (Integral.dpsR0.map rho) ≃+* MvPowerSeries (Fin 151) B) := by
  classical
  obtain ⟨col,eqn,hcol,_,hu⟩ := Integral.exists_unit_minor
  have hd : (Fintype.card (Free col) : WithBot ℕ∞) ≤
      ringKrullDim (AhatAt (Integral.dpsR0.map f)) := by
    rw [Integral.card_free col hcol, hmark]
    exact actual_rational_formal_lower
  obtain ⟨⟨e⟩,hb⟩ := models_of_dimension f hf Integral.dpsR0 Integral.dpsR0_solves
    col hcol eqn hu hd
  let ix : Free col ≃ Fin 151 := Fintype.equivOfCardEq (by
    rw [Integral.card_free col hcol, Fintype.card_fin])
  refine ⟨⟨e.trans (renameEquiv Integral.R0 ix).toRingEquiv⟩,?_⟩
  intro B _ _ rho
  obtain ⟨e'⟩ := hb B rho
  exact ⟨e'.trans (renameEquiv B ix).toRingEquiv⟩

end Brent.Paper2.IntegralConsequences
