import Brent.Paper2.Nonlinear.QuarticQuadraticRemainder
import Mathlib.Tactic.FieldSimp

/-! A quadratic remainder norm supplies an explicit Bezout certificate
for a quadratic matrix polynomial. The certificate uses the original
characteristic polynomial and does not choose eigenvalues or roots. -/
namespace Brent.Paper2.Nonlinear.QuadraticRemainderUnits
open QuarticQuadraticRemainder
noncomputable section
variable {R : Type*} [CommRing R]

def norm (A c r₀ r₁ : R) : R := r₀^2-c*r₀*r₁-A*r₁^2

def conjugatePolynomial (c r₀ r₁ : R) : Polynomial R :=
  Polynomial.C (r₀-c*r₁)-Polynomial.C r₁*Polynomial.X

theorem polynomial_norm (A c r₀ r₁ : R) :
    (Polynomial.X^2+Polynomial.C c*Polynomial.X-Polynomial.C A)*
        Polynomial.C (r₁^2)+
      (Polynomial.C r₀+Polynomial.C r₁*Polynomial.X)*
        conjugatePolynomial c r₀ r₁ =
      Polynomial.C (norm A c r₀ r₁) := by
  simp only [conjugatePolynomial,norm,map_sub,map_mul,map_pow]
  ring

/-- Multiplication in the original quadratic quotient preserves this norm. -/
theorem norm_product (A c x₀ x₁ y₀ y₁ : R) :
    norm A c (x₀*y₀+A*x₁*y₁) (x₁*y₀+(x₀-c*x₁)*y₁)=
      norm A c x₀ x₁*norm A c y₀ y₁ := by
  unfold norm
  ring

local notation "M" => Matrix (Fin 4) (Fin 4) R

def bezoutPolynomial (Y : M) (A c : R) : Polynomial R :=
  let r₀ := remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y) (SmallDet.c3 Y)
  let r₁ := remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y) (SmallDet.c3 Y)
  Polynomial.C (r₁^2)-
    quotient A c (SmallDet.c2 Y) (SmallDet.c3 Y)*conjugatePolynomial c r₀ r₁

theorem characteristic_norm (Y : M) (A c : R) :
    (Polynomial.X^2+Polynomial.C c*Polynomial.X-Polynomial.C A)*
        bezoutPolynomial Y A c+
      Y.charpoly*conjugatePolynomial c
        (remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))
        (remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y) (SmallDet.c3 Y)) =
      Polynomial.C (norm A c
        (remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))
        (remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))) := by
  rw [characteristic_division Y A c]
  unfold bezoutPolynomial
  calc
    _ =
        (Polynomial.X^2+Polynomial.C c*Polynomial.X-Polynomial.C A)*
          Polynomial.C ((remainderOne A c (SmallDet.c1 Y)
            (SmallDet.c2 Y) (SmallDet.c3 Y))^2)+
        (Polynomial.C (remainderZero A c (SmallDet.det4 Y)
            (SmallDet.c2 Y) (SmallDet.c3 Y))+
          Polynomial.C (remainderOne A c (SmallDet.c1 Y)
            (SmallDet.c2 Y) (SmallDet.c3 Y))*Polynomial.X)*
          conjugatePolynomial c
            (remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))
            (remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y) (SmallDet.c3 Y)) := by
      ring
    _ = _ := polynomial_norm A c _ _

/-- Cayley--Hamilton turns the polynomial Bezout identity into an actual
matrix right multiple, with no matrix inverse hypothesis. -/
theorem matrix_certificate (Y : M) (A c : R) :
    (Y^2+c • Y-A • (1 : M))*
        Polynomial.aeval Y (bezoutPolynomial Y A c) =
      norm A c
        (remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))
        (remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y) (SmallDet.c3 Y)) •
        (1 : M) := by
  have h := congrArg (Polynomial.aeval Y) (characteristic_norm Y A c)
  simpa only [map_add,map_mul,map_sub,map_pow,Polynomial.aeval_X,
    Polynomial.aeval_C,Matrix.aeval_self_charpoly,zero_mul,add_zero,
    Algebra.smul_def,mul_one] using h

theorem determinant_nonzero [IsDomain R] (Y : M) (A c : R)
    (h : norm A c
      (remainderZero A c (SmallDet.det4 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))
      (remainderOne A c (SmallDet.c1 Y) (SmallDet.c2 Y) (SmallDet.c3 Y))≠0) :
    (Y^2+c • Y-A • (1 : M)).det≠0 := by
  have hd := congrArg Matrix.det (matrix_certificate Y A c)
  rw [Matrix.det_mul,Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at hd
  intro hz
  rw [hz,zero_mul] at hd
  exact (pow_ne_zero 4 h) hd.symm

section Field
variable {K : Type*} [Field K]

theorem norm_ratio (A c p₀ p₁ : K) (hp : p₀≠0) :
    norm A c p₀ p₁= -(p₀^2)*(p₁/p₀*c+A*(p₁/p₀)^2-1) := by
  unfold norm
  field_simp [hp]
  ring

theorem norm_nonzero_of_ratio (A c p₀ p₁ : K) (hp : p₀≠0)
    (h : p₁/p₀*c+A*(p₁/p₀)^2-1≠0) : norm A c p₀ p₁≠0 := by
  rw [norm_ratio A c p₀ p₁ hp]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hp)) h

end Field
end
end Brent.Paper2.Nonlinear.QuadraticRemainderUnits
