import Brent.Formal.PowerSeriesAdic
import Brent.LocalDimension
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Filtration

/-! A parameter family with an identity first jet detects every order
of a Noetherian marked local ring. This is an alternative to importing
a regular-local-domain theorem, which is not available in the pinned
regular-local-ring module. The proof uses actual monomials, Nakayama
and Krull intersection. No coefficient field in A is assumed. -/
namespace Brent.BinaryScheme.ParameterRigidity
open IsLocalRing MvPowerSeries Finsupp Brent.Formal
open scoped BigOperators

noncomputable section
variable {A k σ : Type*} [CommRing A] [IsLocalRing A]
  [IsNoetherianRing A] [Field k] [Fintype σ] [DecidableEq σ]

private theorem eq_of_le_degree_eq {d e : σ →₀ ℕ}
    (hle : d ≤ e) (hdeg : d.degree = e.degree) : d = e := by
  have h := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
  rw [map_add, hdeg] at h
  have hz : (e-d).degree = 0 := by omega
  exact le_antisymm hle (tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff _).mp hz))

/-- Multiplying a monomial with a coefficient series contributes its
constant coefficient in the same total degree. Higher terms do not
affect this calculation. -/
private theorem leading_of_close
    (a q : MvPowerSeries σ k) (d e : σ →₀ ℕ)
    (hq : LowZero (d.degree+1) (q - monomial d 1))
    (hdeg : e.degree = d.degree) :
    coeff e (a*q) = if e=d then constantCoeff a else 0 := by
  have hh := (LowZero.of_zero a).mul hq
  have hz := hh e (by simpa only [zero_add,hdeg] using Nat.lt_succ_self d.degree)
  rw [mul_sub,map_sub,sub_eq_zero] at hz
  rw [hz,coeff_mul_monomial]
  by_cases he : e=d
  · subst e
    simp [coeff_zero_eq_constantCoeff_apply]
  · have hn : ¬d ≤ e := fun h => he (eq_of_le_degree_eq h hdeg.symm).symm
    simp [hn,he]

variable (f : A →+* MvPowerSeries σ k)
variable (hres : ∀ a : A, constantCoeff (f a) = 0 ↔ a ∈ maximalIdeal A)

include hres in
private theorem map_maximal :
    (maximalIdeal A).map f ≤ mX σ k := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change f a ∈ mX σ k
  have h := lowZero_one_of_constantCoeff ((hres a).mpr ha)
  simpa only [pow_one] using mem_pow_of_lowZero 1 (f a) h

include hres in
private theorem maps_square {a : A} (ha : a ∈ (maximalIdeal A)^2) :
    LowZero 2 (f a) := by
  apply lowZero_of_mem_pow
  have hm : ((maximalIdeal A)^2).map f ≤ (mX σ k)^2 := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono (map_maximal f hres) 2
  exact hm (Ideal.mem_map_of_mem f ha)

variable (y : σ → A) (hb : IdLinear (fun i => f (y i)))

include hres hb in
private theorem y_mem (i : σ) : y i ∈ maximalIdeal A := by
  apply (hres _).mp
  have h := hb i 0 (by simp)
  simpa [map_sub,sub_eq_zero,coeff_zero_eq_constantCoeff_apply] using h

include hb in
private theorem firstCoeff (a : A) (i j : σ) :
    coeff (single j 1) (f a * f (y i)) =
      if j=i then constantCoeff (f a) else 0 := by
  have h := leading_of_close (f a) (f (y i)) (single i 1) (single j 1)
    (by simpa [degree_single,X] using hb i) (by simp)
  simpa [Finsupp.single_left_inj] using h

include hres hb in
/-- A full first jet with no more maximal-ideal generators than parameters
forces the selected lifts to generate the actual maximal ideal. -/
theorem generators_of_full_jet
    (hdim : Module.finrank (ResidueField A) (CotangentSpace A) ≤ Fintype.card σ) :
    maximalIdeal A = Ideal.span (Set.range y) := by
  classical
  let m := maximalIdeal A
  let yy : σ → m := fun i => ⟨y i,y_mem f hres y hb i⟩
  let v : σ → CotangentSpace A := fun i => m.toCotangent (yy i)
  have hli : LinearIndependent (ResidueField A) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    choose a ha using fun i : σ => residue_surjective (R:=A) (c i)
    let z : m := ∑ i, a i • yy i
    have hz : m.toCotangent z = 0 := by
      rw [show m.toCotangent z = ∑ i, c i • v i by
        simp only [z,map_sum,map_smul]
        apply Finset.sum_congr rfl
        intro i _
        change a i • v i = c i • v i
        rw [← IsScalarTower.algebraMap_smul (ResidueField A),
          ResidueField.algebraMap_eq,ha]]
      exact hc
    have hsq : (z : A) ∈ m^2 := (m.toCotangent_eq_zero z).mp hz
    have hval : (z : A) = ∑ i, a i*y i := by
      simp [z,yy,Submodule.coe_smul,smul_eq_mul]
    have hzero := maps_square f hres hsq (single j 1) (by simp)
    rw [hval,map_sum,map_sum] at hzero
    simp only [map_mul,firstCoeff f y hb] at hzero
    have hsum : (∑ x : σ, if j = x then constantCoeff (f (a x)) else 0) = constantCoeff (f (a j)) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · simp
    rw [hsum] at hzero
    have hm := (hres (a j)).mp hzero
    rw [← ha j]
    exact (residue_eq_zero_iff _).mpr hm
  have hspan : Submodule.span (ResidueField A) (Set.range v) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli]
    exact le_antisymm hli.fintype_card_le_finrank hdim
  have hspan' : Submodule.span A (Set.range yy) = ⊤ := by
    apply (CotangentSpace.span_image_eq_top_iff (R:=A)).mp
    rw [← Set.range_comp]
    exact hspan
  have he := congrArg (fun S : Submodule A m => S.map m.subtype) hspan'
  change (Submodule.span A (Set.range yy)).map m.subtype = (⊤ : Submodule A m).map m.subtype at he
  rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp] at he
  exact he.symm

include hres hb in
/-- The normalized parameter map has zero kernel in every degree. -/
theorem injective_of_generators
    (hgen : maximalIdeal A = Ideal.span (Set.range y)) : Function.Injective f := by
  classical
  apply (injective_iff_map_eq_zero f).mpr
  intro x hx
  let m := maximalIdeal A
  have hn : ∀ n : Nat, x ∈ m^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let D := {d : σ →₀ ℕ // d.degree = n}
      letI : Fintype D :=
        ((Finsupp.finite_of_degree_le (σ:=σ) n).subset
          (show {d : σ →₀ ℕ | d.degree = n} ⊆ {d | d.degree ≤ n} from
            fun d hd => le_of_eq hd)).fintype
      let mon : D → A := fun d => d.val.prod fun i j => y i ^ j
      let ev : MvPolynomial σ A →+* A := MvPolynomial.eval y
      have hm : (MvPolynomial.idealOfVars σ A).map ev = m := by
        change (Ideal.span (Set.range (MvPolynomial.X : σ → MvPolynomial σ A))).map ev = _
        rw [Ideal.map_span,← Set.range_comp,show m = Ideal.span (Set.range y) from hgen]
        have he : ev ∘ MvPolynomial.X = y := by
          funext i
          simp [ev]
        rw [he]
      have hev (d : σ →₀ ℕ) :
          ev (MvPolynomial.monomial d 1) = d.prod (fun i j => y i ^ j) := by
        change MvPolynomial.eval₂Hom (RingHom.id A) y (MvPolynomial.monomial d 1) = _
        rw [MvPolynomial.eval₂Hom_monomial]
        simp
      have hpow : m^n = Ideal.span (Set.range mon) := by
        rw [← hm,← Ideal.map_pow,MvPolynomial.pow_idealOfVars_eq_span,Ideal.map_span]
        congr 1
        ext z
        constructor
        · rintro ⟨w,⟨d,hd,rfl⟩,rfl⟩
          exact ⟨⟨d,hd⟩,(hev d).symm⟩
        · rintro ⟨d,rfl⟩
          exact ⟨_,⟨d.val,d.property,rfl⟩,hev d.val⟩
      have hmem : x ∈ Ideal.span (Set.range mon) := hpow ▸ ih
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hmem
      have hmon (d : D) : f (mon d) = bpow (fun i => f (y i)) d.val := by
        simp only [mon,bpow,Finsupp.prod,map_prod,map_pow]
      have hsum : (∑ d : D, f (c d) * bpow (fun i => f (y i)) d.val) = 0 := by
        have h := congrArg f hc
        rw [map_sum,hx] at h
        simpa only [map_mul,hmon] using h
      have hc_mem (d : D) : c d ∈ m := by
        apply (hres _).mp
        have h := congrArg (coeff d.val) hsum
        rw [map_sum,map_zero] at h
        have hterm (e : D) :
            coeff d.val (f (c e) * bpow (fun i => f (y i)) e.val) =
              if d=e then constantCoeff (f (c e)) else 0 := by
          rw [leading_of_close _ _ _ _ (bpow_close hb e.val) (d.property.trans e.property.symm)]
          by_cases he : d=e
          · subst e
            simp
          · have hv : d.val ≠ e.val := fun hh => he (Subtype.ext hh)
            simp [he,hv]
        simp only [hterm] at h
        have hsum' : (∑ e : D, if d=e then constantCoeff (f (c e)) else 0) = constantCoeff (f (c d)) := by
          rw [Finset.sum_eq_single d]
          · simp
          · intro e _ he
            simp [Ne.symm he]
          · simp
        rwa [hsum'] at h
      have hd_mem (d : D) : mon d ∈ m^n := by
        rw [hpow]
        exact Ideal.subset_span ⟨d,rfl⟩
      rw [← hc,pow_succ']
      exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_mul (hc_mem d) (hd_mem d)
  have hi : x ∈ ⨅ n : Nat, m^n := Ideal.mem_iInf.mpr hn
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m (maximalIdeal.isMaximal A).ne_top] at hi
  exact Ideal.mem_bot.mp hi

include hres hb in
theorem injective_of_full_jet
    (hdim : Module.finrank (ResidueField A) (CotangentSpace A) ≤ Fintype.card σ) :
    Function.Injective f :=
  injective_of_generators f hres y hb (generators_of_full_jet f hres y hb hdim)

end
end Brent.BinaryScheme.ParameterRigidity
