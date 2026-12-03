import Brent.Equations
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.AdicCompletion.Algebra

open scoped BigOperators

namespace Brent

section CoordinateRing

variable (R α ι : Type*) [CommRing R] [DecidableEq α] [Fintype ι]

noncomputable def brentIdeal : Ideal (MvPolynomial (Variable α ι) R) :=
  Ideal.span (Set.range (fun (abc : EquationIndex α) =>
    equation R α ι abc.1 abc.2.1 abc.2.2))

/-- The ordered Brent scheme is the spectrum of this quotient. -/
abbrev CoordinateRing := MvPolynomial (Variable α ι) R ⧸ brentIdeal R α ι

variable {R α ι}

theorem eval_equation (d : Decomposition R α ι) (a b c : α × α) :
    MvPolynomial.eval d.coordinates (equation R α ι a b c) =
      d.entry a b c - matrixMultiplicationEntry R a b c := by
  simp [equation, Decomposition.entry, Decomposition.coordinates, map_sum]

noncomputable def pointEvaluation (d : Decomposition R α ι) (h : d.Solves) :
    CoordinateRing R α ι →+* R :=
  Ideal.Quotient.lift (brentIdeal R α ι) (MvPolynomial.eval d.coordinates) <| by
    intro p hp
    have hker : brentIdeal R α ι ≤ RingHom.ker (MvPolynomial.eval d.coordinates) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨⟨a, b, c⟩, rfl⟩
      change MvPolynomial.eval d.coordinates (equation R α ι a b c) = 0
      rw [eval_equation, h a b c, sub_self]
    exact hker hp

theorem pointEvaluation_surjective (d : Decomposition R α ι) (h : d.Solves) :
    Function.Surjective (pointEvaluation d h) := by
  intro x
  exact ⟨Ideal.Quotient.mk _ (MvPolynomial.C x), MvPolynomial.eval_C x⟩

end CoordinateRing

section LocalRing

variable {k α ι : Type*} [Field k] [DecidableEq α] [Fintype ι]

noncomputable def pointIdeal (d : Decomposition k α ι) (h : d.Solves) :
    Ideal (CoordinateRing k α ι) := RingHom.ker (pointEvaluation d h)

instance pointIdeal_isMaximal (d : Decomposition k α ι) (h : d.Solves) :
    (pointIdeal d h).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (pointEvaluation_surjective d h)

noncomputable abbrev PointLocalRing (d : Decomposition k α ι) (h : d.Solves) :=
  Localization.AtPrime (pointIdeal d h)

noncomputable abbrev PointCompletion (d : Decomposition k α ι) (h : d.Solves) :=
  AdicCompletion (R := PointLocalRing d h)
    (IsLocalRing.maximalIdeal (PointLocalRing d h)) (PointLocalRing d h)

noncomputable def pointLocalDimension (d : Decomposition k α ι) (h : d.Solves) :
    WithBot ℕ∞ := ringKrullDim (PointLocalRing d h)

end LocalRing
end Brent
