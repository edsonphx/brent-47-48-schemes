import Brent.Paper2.PublicationHilbert
import Brent.Paper2.FieldLocalCompletion
import Brent.Formal.TruncatedPolynomialComparison

/-! Finite jets of the original marked local rings, derived from the
all-orders completion comparison. This proves the finite-quotient
conclusion independently of a finite interpolation argument. It does
not certify the separate archived sixth-order jet arrays. -/

namespace Brent.Paper2.PublicationFiniteJets
open Brent.Formal IsLocalRing PublicationHilbert
noncomputable section

section Transfer
variable {R S : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
  [CommRing S] [IsLocalRing S]

/-- The exact power quotient, with the same exponent before and after
completion. -/
def originalFinite (e : AdicCompletion (maximalIdeal R) R ≃+* S)
    (n : Nat) : (R ⧸ (maximalIdeal R)^n) ≃+* (S ⧸ (maximalIdeal S)^n) := by
  letI : IsLocalRing (AdicCompletion (maximalIdeal R) R) := e.symm.isLocalRing
  have hm : (extendedMax (R:=R)).map e.toRingHom = maximalIdeal S := by
    rw [extendedMax_eq_maximal]
    exact IsLocalRing.map_maximalIdeal_of_surjective _ e.surjective
  exact (completedFinite (R:=R) n).symm.trans
    (CofinalFiltration.powerEquivOfRingEquiv e _ _ hm n)
end Transfer

section Fields
variable {k : Type} [Field k]

abbrev Truncated (k : Type) [Field k] (n : Nat) :=
  MvPolynomial (Fin 151) k ⧸ (MvPolynomial.idealOfVars (Fin 151) k)^n

/-- At every finite order, the series model is the polynomial quotient
by the power of its full variable ideal. -/
def seriesFinite (n : Nat) :
    (MvPowerSeries (Fin 151) k ⧸
      (maximalIdeal (MvPowerSeries (Fin 151) k))^n) ≃+* Truncated k n := by
  rw [FieldLocalCompletion.series_maximal_eq_variables]
  let J : Ideal (MvPolynomial (Fin 151) k) := ⊥
  have hs : TruncatedPolynomialComparison.seriesIdeal J n =
      (mX (Fin 151) k)^n := by
    simp [J, TruncatedPolynomialComparison.seriesIdeal]
  have hp : TruncatedPolynomialComparison.polynomialIdeal J n =
      (MvPolynomial.idealOfVars (Fin 151) k)^n := by
    simp [J, TruncatedPolynomialComparison.polynomialIdeal,
      TruncatedPolynomialComparison.V]
  exact (Ideal.quotEquivOfEq hs.symm).trans
    ((TruncatedPolynomialComparison.finiteEquiv J n).trans
      (Ideal.quotEquivOfEq hp))
end Fields

def rationalFinite (n : Nat) :
    (RationalLocal ⧸ (maximalIdeal RationalLocal)^n) ≃+* Truncated Rat n :=
  (originalFinite (Classical.choice FieldLocalCompletion.originalRationalCompletion) n).trans
    (seriesFinite n)

def specialFinite (n : Nat) :
    (SpecialLocal ⧸ (maximalIdeal SpecialLocal)^n) ≃+* Truncated (ZMod 3) n :=
  (originalFinite (Classical.choice FieldLocalCompletion.originalSpecialCompletion) n).trans
    (seriesFinite n)

/-- Manuscript Proposition jets: the actual local ring modulo its
seventh maximal-ideal power. -/
theorem rational_sixth_jet :
    Nonempty ((RationalLocal ⧸ (maximalIdeal RationalLocal)^7) ≃+*
      Truncated Rat 7) := ⟨rationalFinite 7⟩

theorem special_sixth_jet :
    Nonempty ((SpecialLocal ⧸ (maximalIdeal SpecialLocal)^7) ≃+*
      Truncated (ZMod 3) 7) := ⟨specialFinite 7⟩

end
end Brent.Paper2.PublicationFiniteJets

#print axioms Brent.Paper2.PublicationFiniteJets.rational_sixth_jet
#print axioms Brent.Paper2.PublicationFiniteJets.special_sixth_jet
