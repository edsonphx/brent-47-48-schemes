import Brent.Paper2.IntegralConsequences
import Brent.Formal.MixedAdicCoefficientComparison
import Mathlib.NumberTheory.Padics.RingHoms

/-! The actual coefficient maps for the integral chart. The unit-minor
hypothesis at an odd prime is on the original integer Jacobian, not an
arbitrary replacement matrix. The conclusions in this file are centered
formal quotients; identifying these with maximal-adic completions is a
separate comparison theorem. -/
namespace Brent.Paper2.IntegralPrimeModels
open MvPowerSeries Brent.Paper2.Formal
open IntegralConsequences
open scoped BigOperators
noncomputable section

section RationalEmbedding
variable (P : Ideal Int) [P.IsPrime]

private theorem denominator_rat_unit (s : P.primeCompl) :
    IsUnit (Int.castRingHom Rat (s : Int)) := by
  apply isUnit_iff_ne_zero.mpr
  change (↑(s : Int) : Rat) ≠ 0
  intro h
  have hz : (s : Int) = 0 := by exact_mod_cast h
  exact s.2 (hz.symm ▸ P.zero_mem)

def toRat : Localization.AtPrime P →+* Rat :=
  IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P)
    (denominator_rat_unit P)

@[simp] theorem toRat_intCast (a : Int) :
    toRat P (a : Localization.AtPrime P) = (a : Rat) := by
  rw [← algebraMap_int_eq, toRat, IsLocalization.lift_eq] <;> rfl


theorem toRat_injective : Function.Injective (toRat P) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq P.primeCompl (toRat P)).mpr
  intro a b
  constructor
  · intro h
    exact congrArg (toRat P) h
  · intro h
    have hh : (a : Rat) = (b : Rat) := by
      simpa only [algebraMap_int_eq, toRat_intCast] using h
    have hab : a = b := by exact_mod_cast hh
    rw [hab]
end RationalEmbedding

section Normalization
variable {A : Type} [CommRing A]

/-- Normalization uses the same original scaled DPS48 table. -/
theorem normalized_map_rat (f : A →+* Rat) (s : Aˣ)
    (hs : (s : A) = 16) : (Integral.dpsOfUnit A s).map f = dps48 Rat := by
  have h16 : f (s : A) = (16 : Rat) := by rw [hs]; norm_num
  have hh := congrArg f (Units.mul_inv s)
  rw [map_mul, map_one, h16] at hh
  have hi : f (↑s⁻¹ : A) = (16 : Rat)⁻¹ := by
    calc
      f (↑s⁻¹ : A) = (16 : Rat)⁻¹ * (16 * f (↑s⁻¹ : A)) := by rw [← mul_assoc]; norm_num
      _ = (16 : Rat)⁻¹ := by rw [hh, mul_one]
  apply Decomposition.eq_of_components
  · funext t a
    simp [Integral.dpsOfUnit, Decomposition.map, dps48]
  · funext t a
    simp [Integral.dpsOfUnit, Decomposition.map, dps48]
  · funext t a
    simp [Integral.dpsOfUnit, Decomposition.map, dps48, hi, div_eq_mul_inv]

/-- Scaling the output factor changes the first two Jacobian column
families by the unit 16 and leaves the third unchanged. -/
def scale (s : Aˣ) (x : V48) : A :=
  match x.2.1 with
  | .u => s
  | .v => s
  | .w => 1

theorem scaled_entry (s : Aˣ) (e : E48) (x : V48) :
    (JInt e x : A) =
      scale s x * (Integral.dpsOfUnit A s).jacobianColumn x e.1 e.2.1 e.2.2 := by
  change (dps48Int.jacobianColumn x e.1 e.2.1 e.2.2 : A) = _
  rw [← jacobianColumn_cast dps48Int x e]
  have hs : (s : A) * (↑s⁻¹ : A) = 1 := Units.mul_inv s
  obtain ⟨t,m,a⟩ := x
  cases m with
  | u =>
    by_cases h : a = e.1
    · simp only [Decomposition.jacobianColumn_eq, Decomposition.map,
        Integral.dpsOfUnit, scale, if_pos h]
      linear_combination -((dps48Int.v t e.2.1 : A) *
        (dps48Int.w t e.2.2 : A)) * hs
    · simp [Decomposition.jacobianColumn_eq, scale, h]
  | v =>
    by_cases h : a = e.2.1
    · simp only [Decomposition.jacobianColumn_eq, Decomposition.map,
        Integral.dpsOfUnit, scale, if_pos h]
      linear_combination -((dps48Int.u t e.1 : A) *
        (dps48Int.w t e.2.2 : A)) * hs
    · simp [Decomposition.jacobianColumn_eq, scale, h]
  | w =>
    by_cases h : a = e.2.2 <;>
      simp [Decomposition.jacobianColumn_eq, Decomposition.map,
        Integral.dpsOfUnit, scale, h]

theorem normalized_minor_unit (s : Aˣ) {n : Nat}
    (col : Fin n → V48) (eqn : Fin n → E48)
    (hu : IsUnit (((JInt.submatrix eqn col).map (Int.castRingHom A)).det)) :
    IsUnit (minorAt (Integral.dpsOfUnit A s) col eqn).det := by
  let M := minorAt (Integral.dpsOfUnit A s) col eqn
  have he : (JInt.submatrix eqn col).map (Int.castRingHom A) =
      Matrix.of (fun i j => scale s (col j) * M i j) := by
    ext i j
    exact scaled_entry s (eqn i) (col j)
  rw [he, Matrix.det_mul_row] at hu
  exact isUnit_of_mul_isUnit_right hu
end Normalization

section Generic
variable {A : Type} [CommRing A] [Nontrivial A]

/-- Once an actual 2153-square minor of the scaled integer table is a
unit, every coefficient base change of the centered normalized DPS48
chart has exactly 151 free variables. No assumption on arbitrary odd
primes is made. -/
theorem models_of_integer_minor (f : A →+* Rat) (hf : Function.Injective f)
    (s : Aˣ) (hs : (s : A) = 16)
    (col : Fin 2153 → V48) (eqn : Fin 2153 → E48)
    (hc : Function.Injective col)
    (hu : IsUnit (((JInt.submatrix eqn col).map (Int.castRingHom A)).det)) :
    Nonempty (AhatAt (Integral.dpsOfUnit A s) ≃+* MvPowerSeries (Fin 151) A) ∧
      ∀ (B : Type) [CommRing B] [Nontrivial B] (rho : A →+* B),
        Nonempty (AhatAt ((Integral.dpsOfUnit A s).map rho) ≃+*
          MvPowerSeries (Fin 151) B) := by
  classical
  have hd : (Fintype.card (Free col) : WithBot ℕ∞) ≤
      ringKrullDim (AhatAt ((Integral.dpsOfUnit A s).map f)) := by
    rw [Integral.card_free col hc, normalized_map_rat f s hs]
    exact actual_rational_formal_lower
  obtain ⟨⟨e⟩,hb⟩ := models_of_dimension f hf (Integral.dpsOfUnit A s)
    (Integral.dpsOfUnit_solves A s hs) col hc eqn (normalized_minor_unit s col eqn hu) hd
  let ix : Free col ≃ Fin 151 := Fintype.equivOfCardEq (by
    rw [Integral.card_free col hc, Fintype.card_fin])
  refine ⟨⟨e.trans (renameEquiv A ix).toRingEquiv⟩,?_⟩
  intro B _ _ rho
  obtain ⟨e'⟩ := hb B rho
  exact ⟨e'.trans (renameEquiv B ix).toRingEquiv⟩
end Generic

section Three
abbrev P3 : Ideal Int := Ideal.span {(3 : Int)}

theorem original_mark_rat :
    Integral.dpsR0.map (toRat P3) = dps48 Rat :=
  normalized_map_rat (toRat P3) Integral.unit16.unit Integral.unit16.unit_spec

/-- Discharge the coefficient-embedding and original-mark premises at 3. -/
theorem actual_local_models :
    Nonempty (AhatAt Integral.dpsR0 ≃+* MvPowerSeries (Fin 151) Integral.R0) ∧
      ∀ (B : Type) [CommRing B] [Nontrivial B] (rho : Integral.R0 →+* B),
        Nonempty (AhatAt (Integral.dpsR0.map rho) ≃+* MvPowerSeries (Fin 151) B) :=
  actual_models_of_embedding (toRat P3) (toRat_injective P3) original_mark_rat

theorem actual_rational_model :
    Nonempty (AhatAt (dps48 Rat) ≃+* MvPowerSeries (Fin 151) Rat) := by
  simpa only [original_mark_rat] using actual_local_models.2 Rat (toRat P3)

theorem actual_special_model :
    Nonempty (AhatAt (dps48Int.map (Int.castRingHom (ZMod 3))) ≃+*
      MvPowerSeries (Fin 151) (ZMod 3)) := by
  simpa only [Integral.dpsR0_mod3] using actual_local_models.2 (ZMod 3) Integral.rho3
end Three

section OddPrime
variable (p : Nat) [Fact p.Prime]

local instance primeIdeal : (Ideal.span {(p : Int)}).IsPrime := by
  have hp := (Fact.out : p.Prime)
  apply (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
  exact Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

abbrev LocalIntegers := Localization.AtPrime (Ideal.span {(p : Int)})

private theorem denominator_residue_unit (s : (Ideal.span {(p : Int)}).primeCompl) :
    IsUnit (Int.castRingHom (ZMod p) (s : Int)) := by
  apply isUnit_iff_ne_zero.mpr
  intro h
  exact s.2 (Ideal.mem_span_singleton.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h))

def residue : LocalIntegers p →+* ZMod p :=
  IsLocalization.lift (M := (Ideal.span {(p : Int)}).primeCompl)
    (S := LocalIntegers p) (denominator_residue_unit p)

@[simp] theorem residue_intCast (a : Int) :
    residue p (a : LocalIntegers p) = (a : ZMod p) := by
  rw [← algebraMap_int_eq, residue, IsLocalization.lift_eq] <;> rfl


theorem unit_of_residue_ne_zero (a : LocalIntegers p)
    (ha : residue p a ≠ 0) : IsUnit a := by
  by_contra hu
  have hm : a ∈ IsLocalRing.maximalIdeal (LocalIntegers p) :=
    (IsLocalRing.mem_maximalIdeal _).mpr hu
  have hle : IsLocalRing.maximalIdeal (LocalIntegers p) ≤ RingHom.ker (residue p) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap]
    intro z hz
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change residue p (algebraMap Int (LocalIntegers p) z) = 0
    rw [algebraMap_int_eq, residue_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Ideal.mem_span_singleton.mp hz)
  exact ha (hle hm)

theorem int_unit (a : Int) (ha : ¬ (p : Int) ∣ a) :
    IsUnit (a : LocalIntegers p) := by
  apply unit_of_residue_ne_zero p
  rw [residue_intCast]
  exact fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h)

theorem not_dvd_sixteen (hodd : p ≠ 2) : ¬ (p : Int) ∣ (16 : Int) := by
  intro h
  have hn : p ∣ (16 : Nat) := by exact_mod_cast h
  have hp : p ∣ 2 ^ 4 := by change p ∣ 16; exact hn
  have h2 := (Fact.out : p.Prime).dvd_of_dvd_pow hp
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1 | h2
  · exact (Fact.out : p.Prime).ne_one h1
  · exact hodd h2

theorem sixteen_unit (hodd : p ≠ 2) : IsUnit (16 : LocalIntegers p) := by
  simpa using int_unit p 16 (not_dvd_sixteen p hodd)

def localPoint (hodd : p ≠ 2) : Decomposition (LocalIntegers p) Vertex Term48 :=
  Integral.dpsOfUnit _ (sixteen_unit p hodd).unit

private theorem denominator_padic_unit (s : (Ideal.span {(p : Int)}).primeCompl) :
    IsUnit (Int.castRingHom (PadicInt p) (s : Int)) := by
  by_contra h
  have hm : ((s : Int) : PadicInt p) ∈ IsLocalRing.maximalIdeal (PadicInt p) :=
    (IsLocalRing.mem_maximalIdeal _).mpr h
  rw [← PadicInt.ker_toZMod] at hm
  have hz : (↑(s : Int) : ZMod p) = 0 := by
    simpa only [RingHom.mem_ker, map_intCast] using hm
  exact s.2 (Ideal.mem_span_singleton.mpr
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz))

def toPadic : LocalIntegers p →+* PadicInt p :=
  IsLocalization.lift (M := (Ideal.span {(p : Int)}).primeCompl)
    (S := LocalIntegers p) (denominator_padic_unit p)

@[simp] theorem toPadic_intCast (a : Int) :
    toPadic p (a : LocalIntegers p) = (a : PadicInt p) := by
  rw [← algebraMap_int_eq, toPadic, IsLocalization.lift_eq] <;> rfl


/-- The precise odd-prime premise is a selected 2153-square minor of the
actual integer-scaled Jacobian whose determinant is not divisible by p. -/
theorem odd_prime_models (hodd : p ≠ 2)
    (col : Fin 2153 → V48) (eqn : Fin 2153 → E48)
    (hc : Function.Injective col)
    (hu : ¬ (p : Int) ∣ (JInt.submatrix eqn col).det) :
    Nonempty (AhatAt (localPoint p hodd) ≃+*
      MvPowerSeries (Fin 151) (LocalIntegers p)) ∧
    Nonempty (AhatAt ((localPoint p hodd).map (residue p)) ≃+*
      MvPowerSeries (Fin 151) (ZMod p)) ∧
    Nonempty (AhatAt ((localPoint p hodd).map (toPadic p)) ≃+*
      MvPowerSeries (Fin 151) (PadicInt p)) := by
  have hm : IsUnit (((JInt.submatrix eqn col).map
      (Int.castRingHom (LocalIntegers p))).det) := by
    rw [← Int.cast_det]
    exact int_unit p _ hu
  let P : Ideal Int := Ideal.span {(p : Int)}
  obtain ⟨h,hb⟩ := models_of_integer_minor (toRat P) (toRat_injective P)
    (sixteen_unit p hodd).unit (sixteen_unit p hodd).unit_spec col eqn hc hm
  exact ⟨h,hb (ZMod p) (residue p),hb (PadicInt p) (toPadic p)⟩

/-- At 3 the required minor exists, so the p-adic centered model has no
unproved arithmetic premise. This is not yet an identification with the
completion of the actual integral local ring. -/
theorem three_padic_model :
    Nonempty (AhatAt ((localPoint 3 (by decide)).map (toPadic 3)) ≃+*
      MvPowerSeries (Fin 151) (PadicInt 3)) := by
  obtain ⟨eqn,col,_,hc,hu⟩ := exists_integral_minor
  exact (odd_prime_models 3 (by decide) col eqn hc hu).2.2


/-! The coefficient-ring completion of the 151-variable integral formal
chart is genuinely mixed-adic. This is deliberately stated for the formal
chart ring: it does not identify it with the completion of the original
localized polynomial Brent ring. -/

/-- The actual maximal-adic completion of the 151-variable formal chart
over the localization at (3) is the 151-variable series ring over Z_3. -/
theorem three_formal_chart_completion :
    AdicCompletion (maximalIdeal (MvPowerSeries (Fin 151) R0))
      (MvPowerSeries (Fin 151) R0) ≃+*
        MvPowerSeries (Fin 151) (PadicInt 3) :=
  Brent.Formal.MixedAdicCoefficientComparison.completionEquiv
    (σ:=Fin 151) 3

/-- The integral coefficient ring remains localized at (3); the target
uses the completed coefficient ring, not an identification of the two. -/
theorem three_formal_chart_completion_of_centered_model :
    Nonempty (AhatAt ((localPoint 3 (by decide)).map (toPadic 3)) ≃+*
      MvPowerSeries (Fin 151) (PadicInt 3)) :=
  three_padic_model

end OddPrime
end
end Brent.Paper2.IntegralPrimeModels
