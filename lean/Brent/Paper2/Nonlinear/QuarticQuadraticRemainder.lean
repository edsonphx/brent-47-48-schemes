import Brent.Paper2.Nonlinear.SmallDet

/-! Exact division of a characteristic quartic by the physical quadratic.

The quotient and the two remainder coordinates are explicit polynomials.
Cayley--Hamilton makes their matrix evaluation zero, without eigenvalues,
root choices, invertibility assumptions, or specialization of coefficients.
-/
namespace Brent.Paper2.Nonlinear.QuarticQuadraticRemainder

variable {R : Type*} [CommRing R]
noncomputable section

def quotient (A c c₂ c₃ : R) : Polynomial R :=
  Polynomial.X^2 + Polynomial.C (c₃-c)*Polynomial.X +
    Polynomial.C (c₂-c*c₃+c^2+A)

def remainderZero (A c c₀ c₂ c₃ : R) : R :=
  c₀+A*c₂-A*c*c₃+A*c^2+A^2

def remainderOne (A c c₁ c₂ c₃ : R) : R :=
  c₁-c*c₂+(c^2+A)*c₃-c^3-2*A*c

theorem polynomial_division (A c c₀ c₁ c₂ c₃ : R) :
    Polynomial.X^4 + Polynomial.C c₃*Polynomial.X^3 +
      Polynomial.C c₂*Polynomial.X^2 + Polynomial.C c₁*Polynomial.X +
      Polynomial.C c₀ =
    (Polynomial.X^2 + Polynomial.C c*Polynomial.X - Polynomial.C A) *
      quotient A c c₂ c₃ +
      Polynomial.C (remainderZero A c c₀ c₂ c₃) +
      Polynomial.C (remainderOne A c c₁ c₂ c₃)*Polynomial.X := by
  simp only [quotient, remainderZero, remainderOne, map_add, map_sub,
    map_mul, map_pow, map_ofNat]
  ring

local notation "M" => Matrix (Fin 4) (Fin 4) R

def matrixQuotient (Y : M) (A c : R) : M :=
  Y^2 + (SmallDet.c3 Y-c) • Y +
    (SmallDet.c2 Y-c*SmallDet.c3 Y+c^2+A) • (1 : M)

theorem characteristic_division (Y : M) (A c : R) :
    Y.charpoly =
      (Polynomial.X^2 + Polynomial.C c*Polynomial.X - Polynomial.C A) *
        quotient A c (SmallDet.c2 Y) (SmallDet.c3 Y) +
      Polynomial.C (remainderZero A c (SmallDet.det4 Y)
        (SmallDet.c2 Y) (SmallDet.c3 Y)) +
      Polynomial.C (remainderOne A c (SmallDet.c1 Y)
        (SmallDet.c2 Y) (SmallDet.c3 Y))*Polynomial.X := by
  rw [SmallDet.charpoly_formula]
  exact polynomial_division A c _ _ _ _

/-- The denominator-cleared matrix identity, in every characteristic. -/
theorem matrix_division_zero (Y : M) (A c : R) :
    (Y^2 + c • Y - A • (1 : M))*matrixQuotient Y A c +
      remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y)
        (SmallDet.c3 Y) • (1 : M) +
      remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y)
        (SmallDet.c3 Y) • Y = 0 := by
  have h := Matrix.aeval_self_charpoly Y
  rw [characteristic_division Y A c] at h
  simpa [quotient, matrixQuotient, Algebra.smul_def] using h

end
end Brent.Paper2.Nonlinear.QuarticQuadraticRemainder
