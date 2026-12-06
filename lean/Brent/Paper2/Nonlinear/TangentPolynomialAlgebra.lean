import Mathlib.Data.Matrix.Mul

/-! Polynomial clearance of a matrix resolvent through a weighted
reference inverse.  The statements use only the displayed matrix
identities and are valid over every commutative ring. -/
namespace Brent.Paper2.Nonlinear.TangentPolynomialAlgebra

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- A weighted inverse of an affine reference gives a weighted inverse
of its normalized pencil, without dividing the scalar weight. -/
theorem weighted_resolvent
    [DecidableEq ι]
    (V J P L L₁ X I : Matrix ι ι R) (q x : R)
    (hL : L = L₁ * (X + x • (1 : Matrix ι ι R)))
    (hJ : q • J = P * L) (hRJ : V * J = 1)
    (hI : (X + x • (1 : Matrix ι ι R)) * I = 1) :
    V * P * L₁ = q • I := by
  calc
    V * P * L₁ = (V * P * L₁) *
        ((X + x • (1 : Matrix ι ι R)) * I) := by rw [hI, mul_one]
    _ = (V * (P * L)) * I := by rw [hL]; simp only [mul_assoc]
    _ = (V * (q • J)) * I := by rw [hJ]
    _ = q • I := by rw [Matrix.mul_smul, hRJ, Matrix.smul_mul, one_mul]

/-- The original donor numerator becomes polynomial after multiplying
by the fixed receiving row. -/
theorem donor_numerator
    (L₀ L₁ X A B : Matrix ι ι R) (a c y : R)
    (hL : L₀ = L₁ * X) :
    L₀ * (y • A - B) + L₁ * ((y+c) • B-a • A) =
      L₁ * (X * (y • A-B)+(y+c) • B-a • A) := by
  rw [hL]
  simp only [Matrix.mul_add, Matrix.mul_sub, mul_assoc, add_sub_assoc]

/-- Both reference inverses disappear from the cleared donor matrix.
The scalar weight need not be a unit or even a nonzero divisor. -/
theorem cleared_resolved
    (V P L₀ L₁ X I A B : Matrix ι ι R) (q a c y : R)
    (hL : L₀ = L₁ * X) (hI : V * P * L₁ = q • I) :
    V * P * (L₀ * (y • A-B)+L₁ * ((y+c) • B-a • A)) =
      q • (I * (X * (y • A-B)+(y+c) • B-a • A)) := by
  rw [donor_numerator L₀ L₁ X A B a c y hL, ← mul_assoc, hI,
    Matrix.smul_mul]

end Brent.Paper2.Nonlinear.TangentPolynomialAlgebra
