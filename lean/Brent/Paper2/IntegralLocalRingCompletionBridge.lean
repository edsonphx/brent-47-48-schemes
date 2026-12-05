import Brent.Paper2.IntegralLocalCompletion
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Actual marked-local finite quotients for DPS48

This module moves the centered polynomial Brent presentation through the
actual localization at the marked prime.  The finite quotients retain the
full centered equation ideal.  The comparison with the formal-series
quotients is made by polynomial truncation, not by a tangent approximation.

The local ring below is written in translated coordinates.  The translation
is the polynomial substitution already defined in IntegralLocalCompletion;
it is an automorphism, so this is the original marked local ring in a
different polynomial coordinate system.
-/

namespace Brent.Paper2.IntegralLocalCompletionBridge

open Brent.Paper2.IntegralLocalCompletion
open Brent.Paper2.Formal
open Brent.Formal
open Brent.Formal.MixedAdicCompleteness
open Brent.Formal.TruncatedPolynomialComparison
open MvPowerSeries IsLocalRing

noncomputable section

local instance fact_three_prime : Fact (Nat.Prime 3) := ⟨by norm_num⟩

abbrev P := IntegralPolynomial
abbrev S := IntegralSeries
abbrev E : Ideal P := centeredPolynomialIdeal Integral.dpsR0

/-- The ambient polynomial local ring at the translated DPS48 mark. -/
abbrev AmbientLocal := Localization.AtPrime markIdeal

/-- The centered Brent equations in the ambient marked localization. -/
def localizedEquations : Ideal AmbientLocal :=
  E.map (algebraMap P AmbientLocal)

/-- The actual marked local ring, expressed in the centered polynomial chart. -/
abbrev CenteredMarkedLocal := AmbientLocal ⧸ localizedEquations

def localQuotient : AmbientLocal →+* CenteredMarkedLocal :=
  Ideal.Quotient.mk localizedEquations

theorem localizedEquations_le_maximal :
    localizedEquations ≤ maximalIdeal AmbientLocal := by
  rw [← Localization.AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono
    (centeredPolynomialIdeal_le_markIdeal Integral.dpsR0_solves)

instance centeredMarkedLocal_nontrivial : Nontrivial CenteredMarkedLocal :=
  Function.Surjective.nontrivial (Ideal.Quotient.mk_surjective (I := localizedEquations))

instance centeredMarkedLocal_isLocalRing : IsLocalRing CenteredMarkedLocal :=
  IsLocalRing.of_surjective' localQuotient Ideal.Quotient.mk_surjective

theorem centeredMarkedLocal_maximalIdeal :
    maximalIdeal CenteredMarkedLocal =
      (maximalIdeal AmbientLocal).map localQuotient := by
  letI : IsLocalHom localQuotient :=
    IsLocalHom.of_surjective localQuotient Ideal.Quotient.mk_surjective
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ maximalIdeal AmbientLocal := by
      rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
      intro hy
      exact hx (hy.map localQuotient)
    exact Ideal.mem_map_of_mem localQuotient hy
  · exact IsLocalRing.map_maximalIdeal_le localQuotient

theorem markIdeal_map_centeredMarkedLocal :
    markIdeal.map (algebraMap P CenteredMarkedLocal) =
      maximalIdeal CenteredMarkedLocal := by
  calc
    markIdeal.map (algebraMap P CenteredMarkedLocal) =
        (markIdeal.map (algebraMap P AmbientLocal)).map localQuotient := by
          rw [Ideal.map_map]
          rfl
    _ = (maximalIdeal AmbientLocal).map localQuotient := by
          rw [← Localization.AtPrime.map_eq_maximalIdeal]
    _ = maximalIdeal CenteredMarkedLocal :=
          centeredMarkedLocal_maximalIdeal.symm

/-- The coefficient and variable ideals in the centered polynomial ring. -/
def polynomialCoefficientIdeal : Ideal P :=
  Ideal.span {MvPolynomial.C (3 : Integral.R0)}

def polynomialVariableIdeal : Ideal P :=
  MvPolynomial.idealOfVars IntegralVariables Integral.R0

/-- The rectangular mixed-adic filtration in the centered polynomial ring. -/
def polynomialRectangle (n : Nat) : Ideal P :=
  polynomialCoefficientIdeal ^ n ⊔ polynomialVariableIdeal ^ n

def actualLevel (n : Nat) : Ideal CenteredMarkedLocal :=
  (polynomialRectangle n).map (algebraMap P CenteredMarkedLocal)

def actualFiltration :
    CofinalFiltration (maximalIdeal CenteredMarkedLocal) where
  level := actualLevel
  decreasing := by
    intro m n h
    apply Ideal.map_mono
    exact sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower n := by
    rw [markIdeal_map_centeredMarkedLocal, ← Ideal.map_pow]
    apply Ideal.map_mono
    rw [markIdeal_eq]
    have h :
        (polynomialVariableIdeal ⊔ polynomialCoefficientIdeal) ^ (n+n) ≤
          polynomialVariableIdeal ^ n ⊔ polynomialCoefficientIdeal ^ n :=
      Ideal.sup_pow_add_le_pow_sup_pow
    simpa [polynomialRectangle, polynomialVariableIdeal,
      polynomialCoefficientIdeal, sup_comm] using h
  upper n := by
    rw [markIdeal_map_centeredMarkedLocal, ← Ideal.map_pow]
    apply Ideal.map_mono
    rw [markIdeal_eq]
    unfold polynomialRectangle polynomialVariableIdeal polynomialCoefficientIdeal
    exact sup_le
      (Ideal.pow_right_mono le_sup_right n)
      (Ideal.pow_right_mono le_sup_left n)

/-- The centered equation ideal is contained in the maximal ideal of the
formal series ring, since every centered Brent equation has zero constant
coefficient. -/
theorem centeredEquation_le_seriesMaximal :
    idealAt Integral.dpsR0 ≤ maximalIdeal S := by
  apply Ideal.span_le.mpr
  rintro _ ⟨e, rfl⟩
  rw [IsLocalRing.mem_maximalIdeal]
  intro hu
  have hcc := (MvPowerSeries.isUnit_iff_constantCoeff).mp hu
  rw [constantCoeff_eqAt Integral.dpsR0_solves e] at hcc
  exact (not_isUnit_zero hcc)

instance formalLocal_nontrivial : Nontrivial (AhatAt Integral.dpsR0) :=
  Function.Surjective.nontrivial
    (Ideal.Quotient.mk_surjective (I := idealAt Integral.dpsR0))

instance formalLocal_isLocalRing : IsLocalRing (AhatAt Integral.dpsR0) :=
  IsLocalRing.of_surjective'
    (Ideal.Quotient.mk (idealAt Integral.dpsR0))
    Ideal.Quotient.mk_surjective

theorem formalLocal_maximalIdeal :
    maximalIdeal (AhatAt Integral.dpsR0) =
      (maximalIdeal S).map (Ideal.Quotient.mk (idealAt Integral.dpsR0)) := by
  let f : S →+* AhatAt Integral.dpsR0 :=
    Ideal.Quotient.mk (idealAt Integral.dpsR0)
  letI : IsLocalHom f := IsLocalHom.of_surjective f Ideal.Quotient.mk_surjective
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy : y ∈ maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal] at hx ⊢
      intro hy
      exact hx (hy.map f)
    exact Ideal.mem_map_of_mem f hy
  · exact IsLocalRing.map_maximalIdeal_le f

def formalLevel (n : Nat) : Ideal (AhatAt Integral.dpsR0) :=
  (rectangle (σ:=IntegralVariables) (3 : Integral.R0) n).map
    (Ideal.Quotient.mk (idealAt Integral.dpsR0))

def formalFiltration :
    CofinalFiltration (maximalIdeal (AhatAt Integral.dpsR0)) where
  level := formalLevel
  decreasing := by
    intro m n h
    apply Ideal.map_mono
    exact sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)
  lower n := by
    rw [formalLocal_maximalIdeal, ← Ideal.map_pow,
      MixedAdicCompleteness.maximalIdeal_eq (σ:=IntegralVariables)
        (3 : Integral.R0) (MixedAdicCoefficientComparison.local_maximal 3)]
    apply Ideal.map_mono
    exact mixed_to_rectangle (σ:=IntegralVariables) (3 : Integral.R0) n
  upper n := by
    rw [formalLocal_maximalIdeal, ← Ideal.map_pow,
      MixedAdicCompleteness.maximalIdeal_eq (σ:=IntegralVariables)
        (3 : Integral.R0) (MixedAdicCoefficientComparison.local_maximal 3)]
    apply Ideal.map_mono
    exact rectangle_to_mixed (σ:=IntegralVariables) (3 : Integral.R0) n

theorem mark_pow_le_polynomialRectangle (n : Nat) :
    markIdeal ^ (n+n) ≤ E ⊔ polynomialRectangle n := by
  have h :
      (polynomialVariableIdeal ⊔ polynomialCoefficientIdeal) ^ (n+n) ≤
        polynomialVariableIdeal ^ n ⊔ polynomialCoefficientIdeal ^ n :=
    Ideal.sup_pow_add_le_pow_sup_pow
  rw [markIdeal_eq]
  have h' : markIdeal ^ (n+n) ≤ polynomialRectangle n := by
    simpa [polynomialRectangle, polynomialVariableIdeal,
      polynomialCoefficientIdeal, sup_comm] using h
  exact h'.trans le_sup_right

theorem polynomialRectangle_antitone {m n : Nat} (h : m ≤ n) :
    polynomialRectangle n ≤ polynomialRectangle m :=
  sup_le_sup (Ideal.pow_le_pow_right h) (Ideal.pow_le_pow_right h)

def localizedRectangle (n : Nat) : Ideal AmbientLocal :=
  (polynomialRectangle n).map (algebraMap P AmbientLocal)

theorem actualLevel_eq (n : Nat) :
    actualLevel n = (localizedRectangle n).map localQuotient := by
  simp [actualLevel, localizedRectangle, localQuotient,
    Ideal.map_map, CenteredMarkedLocal]

theorem localizedSum_eq (n : Nat) :
    localizedEquations ⊔ localizedRectangle n =
      (E ⊔ polynomialRectangle n).map (algebraMap P AmbientLocal) := by
  rw [localizedEquations, localizedRectangle, Ideal.map_sup]

/-- The exact finite quotient of the translated marked local ring. -/
def finiteComparison (n : Nat) :
    (CenteredMarkedLocal ⧸ actualLevel n) ≃+*
      (AhatAt Integral.dpsR0 ⧸ formalLevel n) := by
  let J : Ideal P := E ⊔ polynomialCoefficientIdeal ^ n
  let Rn : Ideal P := polynomialRectangle n
  have hpoly :
      TruncatedPolynomialComparison.polynomialIdeal J n = E ⊔ Rn := by
    simp [TruncatedPolynomialComparison.polynomialIdeal, J, Rn,
      polynomialRectangle, polynomialVariableIdeal,
      polynomialCoefficientIdeal, sup_assoc]
  have hseries :
      TruncatedPolynomialComparison.seriesIdeal J n =
        idealAt Integral.dpsR0 ⊔
          rectangle (σ:=IntegralVariables) (3 : Integral.R0) n := by
    have hc :
        polynomialCoefficientIdeal.map polyToSeries =
          MixedAdicCompleteness.coefficientIdeal (σ:=IntegralVariables) (3 : Integral.R0) := by
      rw [polynomialCoefficientIdeal,
        MixedAdicCompleteness.coefficientIdeal, Ideal.map_span,
        Set.image_singleton]
      simp [polyToSeries]
    have hJ :
        J.map polyToSeries =
          idealAt Integral.dpsR0 ⊔
            (MixedAdicCompleteness.coefficientIdeal
              (σ:=IntegralVariables) (3 : Integral.R0)) ^ n := by
      rw [J, Ideal.map_sup, centeredPolynomialIdeal_map,
        Ideal.map_pow, hc]
    rw [TruncatedPolynomialComparison.seriesIdeal, hJ]
    rfl
  have hpow : markIdeal ^ (n+n) ≤ E ⊔ Rn :=
    mark_pow_le_polynomialRectangle n
  let e0 :
      (CenteredMarkedLocal ⧸ actualLevel n) ≃+*
        (AmbientLocal ⧸ (localizedEquations ⊔ localizedRectangle n)) :=
    (Ideal.quotEquivOfEq (actualLevel_eq n)).trans
      (Ideal.quotQuotEquivQuotSup localizedEquations (localizedRectangle n))
  let e1 :
      (AmbientLocal ⧸ (localizedEquations ⊔ localizedRectangle n)) ≃+*
        (P ⧸ (E ⊔ Rn)) :=
    (Ideal.quotEquivOfEq (localizedSum_eq n)).trans
      (FiniteLocalizationComparison.quotientEquiv markIdeal (E ⊔ Rn) hpow)
  let e2 :
      (P ⧸ (E ⊔ Rn)) ≃+*
        (S ⧸ (idealAt Integral.dpsR0 ⊔
          rectangle (σ:=IntegralVariables) (3 : Integral.R0) n)) :=
    (Ideal.quotEquivOfEq hpoly.symm).trans
      ((TruncatedPolynomialComparison.finiteEquiv J n).symm.trans
        (Ideal.quotEquivOfEq hseries))
  let e3 :
      (S ⧸ (idealAt Integral.dpsR0 ⊔
        rectangle (σ:=IntegralVariables) (3 : Integral.R0) n)) ≃+*
        (AhatAt Integral.dpsR0 ⧸ formalLevel n) :=
    (Ideal.quotQuotEquivQuotSup (idealAt Integral.dpsR0)
      (rectangle (σ:=IntegralVariables) (3 : Integral.R0) n)).symm
  exact e0.trans (e1.trans (e2.trans e3))

end
end Brent.Paper2.IntegralLocalCompletionBridge
