import Brent.Paper2.FieldModelGeometry
import Brent.Formal.TruncatedPolynomialComparison
import Brent.Formal.FiniteLocalizationComparison
import Brent.Formal.MixedAdicCompleteness
import Brent.Formal.CofinalCompletion

/-! Actual field-valued local completions, retaining the original
polynomial equations and the original marked localization. All finite
quotients are compared at their own powers of the marked ideals. -/
namespace Brent.Paper2.FieldLocalCompletion
open Brent.Formal Brent.Paper2.Formal MvPowerSeries IsLocalRing

noncomputable section
variable {k : Type} [Field k]
abbrev P := MvPolynomial V48 k
abbrev S := MvPowerSeries V48 k
abbrev polyToSeries : P (k:=k) →+* S (k:=k) :=
  MvPolynomial.coeToMvPowerSeries.ringHom

/-- Evaluation of a centered polynomial at the marked point, i.e.
at zero in the translated coordinates. -/
def evalAtZero : P →+* k :=
  MvPolynomial.eval₂Hom (RingHom.id k) (fun _ => 0)

theorem evalAtZero_C (a : k) :
    evalAtZero (MvPolynomial.C a) = a := by
  simp [evalAtZero]

theorem evalAtZero_X (x : V48) :
    evalAtZero (MvPolynomial.X x) = 0 := by
  simp [evalAtZero]

theorem sub_const_mem_variables (p : P) :
    p - MvPolynomial.C (MvPolynomial.coeff 0 p) ∈
      MvPolynomial.idealOfVars V48 k := by
  classical
  rw [MvPolynomial.idealOfVars, Set.range_eq_image,
    MvPolynomial.mem_ideal_span_X_image]
  intro d hd
  by_contra h
  have hd0 : d = 0 := by
    apply Finsupp.ext
    intro i
    by_contra hi
    exact h ⟨i, Finset.mem_univ i, hi⟩
  subst d
  have hc : (p - MvPolynomial.C (MvPolynomial.coeff 0 p)).coeff 0 = 0 := by
    simp
  exact (MvPolynomial.mem_support_iff.mp hd) hc

theorem evalAtZero_eq_coeff_zero (p : P) :
    evalAtZero p = MvPolynomial.coeff 0 p := by
  have hV : MvPolynomial.idealOfVars V48 k ≤
      RingHom.ker evalAtZero := by
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [evalAtZero]
  have hrest : evalAtZero
      (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) = 0 :=
    RingHom.mem_ker.mp (hV (sub_const_mem_variables p))
  calc
    evalAtZero p =
        evalAtZero (MvPolynomial.C (MvPolynomial.coeff 0 p) +
          (p - MvPolynomial.C (MvPolynomial.coeff 0 p))) := by
            congr 1
            ring
    _ = evalAtZero (MvPolynomial.C (MvPolynomial.coeff 0 p)) +
        evalAtZero (p - MvPolynomial.C (MvPolynomial.coeff 0 p)) := map_add _ _ _
    _ = MvPolynomial.coeff 0 p := by rw [evalAtZero_C, hrest, add_zero]

theorem evalAtZero_ker :
    RingHom.ker evalAtZero = MvPolynomial.idealOfVars V48 k := by
  apply le_antisymm
  · intro p hp
    have hc : MvPolynomial.coeff 0 p = 0 := by
      simpa [evalAtZero_eq_coeff_zero] using (RingHom.mem_ker.mp hp)
    have hv := sub_const_mem_variables p
    simpa [hc] using hv
  · rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp [evalAtZero]


/-- The polynomial coordinate change used in the marked chart. -/
def centeredPolynomialEval (q : Decomposition k Vertex Term48) :
    P →+* P :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* P)
    (fun x => MvPolynomial.C (q.coordinates x) + MvPolynomial.X x)

def centeredSeriesEval (q : Decomposition k Vertex Term48) :
    P →+* S :=
  MvPolynomial.eval₂Hom (MvPowerSeries.C : k →+* S)
    (fun x => MvPowerSeries.C (q.coordinates x) + MvPowerSeries.X x)

def centeredPolynomialEquation
    (q : Decomposition k Vertex Term48) (e : E48) :
    P :=
  centeredPolynomialEval q (equation k Vertex Term48 e.1 e.2.1 e.2.2)

/-- The inverse translation of the centered polynomial coordinates. -/
def uncenteredPolynomialEval (q : Decomposition k Vertex Term48) :
    P →+* P :=
  MvPolynomial.eval₂Hom (MvPolynomial.C : k →+* P)
    (fun x => MvPolynomial.C (-q.coordinates x) + MvPolynomial.X x)

theorem uncentered_comp_centered (q : Decomposition k Vertex Term48) :
    (uncenteredPolynomialEval q).comp (centeredPolynomialEval q) =
      RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
  · intro x
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
    ring

theorem centered_comp_uncentered (q : Decomposition k Vertex Term48) :
    (centeredPolynomialEval q).comp (uncenteredPolynomialEval q) =
      RingHom.id P := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
  · intro x
    simp [uncenteredPolynomialEval, centeredPolynomialEval]
    ring

def centeredPolynomialEquiv (q : Decomposition k Vertex Term48) :
    P ≃+* P :=
  RingEquiv.ofBijective (centeredPolynomialEval q) ⟨
    (fun x y hxy => by
      have hh := congrArg (uncenteredPolynomialEval q) hxy
      have hleft (z : P) :
          uncenteredPolynomialEval q (centeredPolynomialEval q z) = z := by
        have := congrArg (fun f => f z) (uncentered_comp_centered q)
        simpa [RingHom.comp_apply] using this
      rw [hleft x, hleft y] at hh
      exact hh),
    (fun y => by
      refine ⟨uncenteredPolynomialEval q y, ?_⟩
      have := congrArg (fun f => f y) (centered_comp_uncentered q)
      simpa [RingHom.comp_apply] using this)⟩

def centeredPolynomialIdeal (q : Decomposition k Vertex Term48) :
    Ideal P :=
  Ideal.span (Set.range (centeredPolynomialEquation q))

theorem centeredPolynomialEval_coe
    (q : Decomposition k Vertex Term48) (p : P) :
    polyToSeries (centeredPolynomialEval q p) =
        centeredSeriesEval q p := by
  have h :
      polyToSeries.comp (centeredPolynomialEval q) =
          centeredSeriesEval q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [centeredPolynomialEval, centeredSeriesEval,
        polyToSeries]
    · intro x
      simp [centeredPolynomialEval, centeredSeriesEval,
        TruncatedPolynomialComparison.inclusion]
  exact DFunLike.congr_fun h p

theorem centeredPolynomialEquation_coe
    (q : Decomposition k Vertex Term48) (e : E48) :
    polyToSeries (centeredPolynomialEquation q e) =
        eqAt q e := by
  rw [centeredPolynomialEquation, centeredPolynomialEval_coe]
  rfl

theorem centeredPolynomialIdeal_eq_map (q : Decomposition k Vertex Term48) :
    centeredPolynomialIdeal q =
      (Brent.brentIdeal k Vertex Term48).map (centeredPolynomialEval q) := by
  rw [centeredPolynomialIdeal, Brent.brentIdeal, Ideal.map_span, ← Set.range_comp]
  rfl


theorem centeredPolynomialIdeal_map
    (q : Decomposition k Vertex Term48) :
    (centeredPolynomialIdeal q).map polyToSeries = idealAt q := by
  rw [centeredPolynomialIdeal, idealAt, Ideal.map_span, ← Set.range_comp]
  congr 1
  funext e
  exact centeredPolynomialEquation_coe q e

theorem evalAtZero_centeredPolynomialEval
    (q : Decomposition k Vertex Term48) (p : P) :
    evalAtZero (centeredPolynomialEval q p) =
      MvPolynomial.eval q.coordinates p := by
  have h :
      evalAtZero.comp (centeredPolynomialEval q) =
        MvPolynomial.eval q.coordinates := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalAtZero, centeredPolynomialEval]
    · intro x
      simp [evalAtZero, centeredPolynomialEval]
  exact DFunLike.congr_fun h p



variable (q : Decomposition k Vertex Term48) (hq : q.Solves)

theorem centered_le_variables :
    centeredPolynomialIdeal q ≤ MvPolynomial.idealOfVars V48 k := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  rw [← evalAtZero_ker]
  apply RingHom.mem_ker.mpr
  rw [centeredPolynomialEquation,evalAtZero_centeredPolynomialEval,
    Brent.eval_equation,hq e.1 e.2.1 e.2.2,sub_self]

abbrev Centered := P (k:=k) ⧸ centeredPolynomialIdeal q

def centerMarkHom : Centered q →+* k :=
  Ideal.Quotient.lift _ evalAtZero
    (fun p h => by
      have hp := centered_le_variables q hq h
      rw [← evalAtZero_ker] at hp
      exact RingHom.mem_ker.mp hp)

def centerMark : Ideal (Centered q) := RingHom.ker (centerMarkHom q hq)

theorem centerMark_eq_map :
    centerMark q hq = (MvPolynomial.idealOfVars V48 k).map
      (Ideal.Quotient.mk (centeredPolynomialIdeal q)) := by
  have hc : (centerMark q hq).comap
      (Ideal.Quotient.mk (centeredPolynomialIdeal q)) =
        MvPolynomial.idealOfVars V48 k := by
    rw [centerMark,← RingHom.comap_ker,← evalAtZero_ker]
    rfl
  rw [← hc]
  exact (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective _).symm

def originalToCentered : CoordinateRing k Vertex Term48 ≃+* Centered q :=
  CofinalFiltration.quotientEquivOfRingEquiv (centeredPolynomialEquiv q)
    (brentIdeal k Vertex Term48) (centeredPolynomialIdeal q)
    (centeredPolynomialIdeal_eq_map q)

theorem originalToCentered_mk (p : P (k:=k)) :
    originalToCentered q (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (centeredPolynomialEval q p) := rfl

theorem originalToCentered_residue :
    (centerMarkHom q hq).comp (originalToCentered q).toRingHom =
      pointEvaluation q hq := by
  apply RingHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  change centerMarkHom q hq (originalToCentered q (Ideal.Quotient.mk _ p)) =
    MvPolynomial.eval q.coordinates p
  rw [originalToCentered_mk]
  exact evalAtZero_centeredPolynomialEval q p

theorem originalToCentered_mark :
    (pointIdeal q hq).map (originalToCentered q).toRingHom = centerMark q hq := by
  have hc : (centerMark q hq).comap (originalToCentered q).toRingHom =
      pointIdeal q hq := by
    rw [centerMark,← RingHom.comap_ker,originalToCentered_residue,pointIdeal]
  rw [← hc]
  exact Ideal.map_comap_of_surjective _ (originalToCentered q).surjective _

theorem series_maximal_eq_variables (σ : Type) [Fintype σ] [DecidableEq σ] :
    maximalIdeal (MvPowerSeries σ k) = mX σ k := by
  rw [MixedAdicCompleteness.maximalIdeal_eq (0:k)
    (by rw [IsLocalRing.maximalIdeal_eq_bot]; simp)]
  simp [MixedAdicCompleteness.mixedIdeal,MixedAdicCompleteness.coefficientIdeal]

section FormalComparison
variable [Nontrivial (AhatAt q)]

theorem formalMark_eq_map :
    maximalIdeal (AhatAt q) =
      (mX V48 k).map (Ideal.Quotient.mk (idealAt q)) := by
  letI : IsLocalHom (Ideal.Quotient.mk (idealAt q)) :=
    IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  rw [← series_maximal_eq_variables (k:=k) V48]
  exact (IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm

def relationAt (_ : Nat) : Ideal (P (k:=k)) := centeredPolynomialIdeal q

theorem relationAt_series (n : Nat) :
    TruncatedPolynomialComparison.seriesIdealOf (relationAt q) n =
      idealAt q ⊔ (mX V48 k)^n := by
  rw [TruncatedPolynomialComparison.seriesIdealOf,relationAt,centeredPolynomialIdeal_map]
  rfl

/-- Every finite quotient keeps the centered Brent relation ideal.
The comparison is not a tangent-space calculation. -/
def centeredFinite (n : Nat) :
    (Centered q ⧸ (centerMark q hq)^n) ≃+*
      (AhatAt q ⧸ (maximalIdeal (AhatAt q))^n) := by
  have hC : (centerMark q hq)^n =
      (MvPolynomial.idealOfVars V48 k ^ n).map
        (Ideal.Quotient.mk (centeredPolynomialIdeal q)) := by
    rw [centerMark_eq_map,Ideal.map_pow]
  have hQ : (maximalIdeal (AhatAt q))^n =
      ((mX V48 k)^n).map (Ideal.Quotient.mk (idealAt q)) := by
    rw [formalMark_eq_map q hq,Ideal.map_pow]
  exact (Ideal.quotEquivOfEq hC).trans
    ((DoubleQuot.quotQuotEquivQuotSup (centeredPolynomialIdeal q)
      (MvPolynomial.idealOfVars V48 k ^ n)).trans
      ((TruncatedPolynomialComparison.finiteEquivOf (relationAt q) n).symm.trans
        ((Ideal.quotEquivOfEq (relationAt_series q n)).trans
          ((DoubleQuot.quotQuotEquivQuotSup (idealAt q)
            ((mX V48 k)^n)).symm.trans (Ideal.quotEquivOfEq hQ).symm))))

@[simp] theorem centeredFinite_mk (n : Nat) (p : P (k:=k)) :
    centeredFinite q hq n (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ p)) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (polyToSeries p)) := by
  unfold centeredFinite
  simp only [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk,
    DoubleQuot.quotQuotEquivQuotSup_quotQuotMk,
    TruncatedPolynomialComparison.finiteEquivOf_symm_mk,
    DoubleQuot.quotQuotEquivQuotSup_symm_quotQuotMk] <;> rfl

theorem centeredFinite_compatible :
    CofinalFiltration.Compatible (CofinalFiltration.powers (centerMark q hq))
      (CofinalFiltration.powers (maximalIdeal (AhatAt q))) (centeredFinite q hq) := by
  intro m n h z
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective a
  simp [centeredFinite_mk]

def localFiltration : CofinalFiltration (maximalIdeal (PointLocalRing q hq)) where
  level n := ((pointIdeal q hq)^n).map
    (algebraMap (CoordinateRing k Vertex Term48) (PointLocalRing q hq))
  decreasing := fun _ _ h => Ideal.map_mono (Ideal.pow_le_pow_right h)
  lower n := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,← Ideal.map_pow]
    exact Ideal.map_mono (Ideal.pow_le_pow_right (by omega))
  upper n := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal,← Ideal.map_pow]

def localFinite (n : Nat) :
    (PointLocalRing q hq ⧸ (localFiltration q hq).level n) ≃+*
      (CoordinateRing k Vertex Term48 ⧸ (pointIdeal q hq)^n) :=
  FiniteLocalizationComparison.quotientEquiv (pointIdeal q hq)
    ((pointIdeal q hq)^n) le_rfl

theorem localFinite_compatible :
    CofinalFiltration.Compatible (localFiltration q hq)
      (CofinalFiltration.powers (pointIdeal q hq)) (localFinite q hq) := by
  intro m n h z
  exact RingHom.congr_fun
    (FiniteLocalizationComparison.quotientEquiv_compatible (pointIdeal q hq)
      ((pointIdeal q hq)^n) le_rfl ((pointIdeal q hq)^m) le_rfl
      (Ideal.pow_le_pow_right h)) z

/-- Comparison of the actual PointCompletion, not an abstract
centered quotient postulated to be a completion. -/
def pointCompletionToFormalCompletion :
    PointCompletion q hq ≃+*
      AdicCompletion (maximalIdeal (AhatAt q)) (AhatAt q) :=
  (CofinalFiltration.completionEquiv (localFiltration q hq)
    (CofinalFiltration.powers (pointIdeal q hq))
    (localFinite q hq) (localFinite_compatible q hq)).trans
    ((CofinalFiltration.completionEquivOfRingEquiv (originalToCentered q)
      (pointIdeal q hq) (centerMark q hq) (originalToCentered_mark q hq)).trans
      (CofinalFiltration.completionEquiv
        (CofinalFiltration.powers (centerMark q hq))
        (CofinalFiltration.powers (maximalIdeal (AhatAt q)))
        (centeredFinite q hq) (centeredFinite_compatible q hq)))

theorem series_complete (n : Nat) :
    IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) k))
      (MvPowerSeries (Fin n) k) := by
  rw [MixedAdicCompleteness.maximalIdeal_eq (0:k)
    (by rw [IsLocalRing.maximalIdeal_eq_bot]; simp)]
  apply MixedAdicCompleteness.complete_of_coefficient
  simpa using (inferInstance : IsAdicComplete (⊥ : Ideal k) k)

def seriesCompletionEquiv (n : Nat) :
    AdicCompletion (maximalIdeal (MvPowerSeries (Fin n) k))
      (MvPowerSeries (Fin n) k) ≃+* MvPowerSeries (Fin n) k := by
  letI := series_complete (k:=k) n
  exact (RingEquiv.ofBijective
    (algebraMap (MvPowerSeries (Fin n) k)
      (AdicCompletion (maximalIdeal (MvPowerSeries (Fin n) k))
        (MvPowerSeries (Fin n) k))) (AdicCompletion.of_bijective _ _)).symm

end FormalComparison

theorem pointCompletion_model (n : Nat)
    (he : Nonempty (AhatAt q ≃+* MvPowerSeries (Fin n) k)) :
    Nonempty (PointCompletion q hq ≃+* MvPowerSeries (Fin n) k) := by
  letI : Nontrivial (AhatAt q) := FieldModelGeometry.quotient_nontrivial q hq
  obtain ⟨e⟩ := he
  letI : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have hm := IsLocalRing.map_maximalIdeal_of_surjective e.toRingHom e.surjective
  exact ⟨(pointCompletionToFormalCompletion q hq).trans
    ((CofinalFiltration.completionEquivOfRingEquiv e
      (maximalIdeal (AhatAt q)) (maximalIdeal (MvPowerSeries (Fin n) k)) hm).trans
      (seriesCompletionEquiv (k:=k) n))⟩

theorem originalRationalCompletion :
    Nonempty (PointCompletion (dps48 Rat) dps48_rat_solves ≃+*
      MvPowerSeries (Fin 151) Rat) :=
  pointCompletion_model (dps48 Rat) dps48_rat_solves 151
    IntegralPrimeModels.actual_rational_model

theorem originalSpecialCompletion :
    Nonempty (PointCompletion FieldModelGeometry.special
      FieldModelGeometry.special_solves ≃+* MvPowerSeries (Fin 151) (ZMod 3)) :=
  pointCompletion_model FieldModelGeometry.special FieldModelGeometry.special_solves 151
    IntegralPrimeModels.actual_special_model

theorem normalizedSpecialCompletion :
    Nonempty (PointCompletion (dps48 (ZMod 3)) dps48_mod3_solves ≃+*
      MvPowerSeries (Fin 151) (ZMod 3)) := by
  simpa only [FieldModelGeometry.special_eq] using originalSpecialCompletion

end
end Brent.Paper2.FieldLocalCompletion
