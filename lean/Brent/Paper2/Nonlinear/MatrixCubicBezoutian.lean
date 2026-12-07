import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Module

/-! Exact symmetric division of a cubic matrix pencil against a
weighted affine donor.  The resulting Bezoutian becomes affine in the
root product on the original ruling relation. -/
namespace Brent.Paper2.Nonlinear.MatrixCubicBezoutian

variable {R ι : Type*} [CommRing R] [Fintype ι]
abbrev M := Matrix ι ι R

def cubic (E₀ E₁ E₂ E₃ : M (R:=R) (ι:=ι)) (x : R) : M (R:=R) (ι:=ι) :=
  E₀+x • E₁+x^2 • E₂+x^3 • E₃

def quadratic (U₀ U₁ U₂ : M (R:=R) (ι:=ι)) (x : R) : M (R:=R) (ι:=ι) :=
  U₀+x • U₁+x^2 • U₂

def bezoutian (E₀ E₁ E₂ E₃ U₀ U₁ U₂ : M (R:=R) (ι:=ι))
    (s q : R) : M (R:=R) (ι:=ι) :=
  E₁*U₀-E₀*U₁+s • (E₂*U₀-E₀*U₂)+q • (E₂*U₁-E₁*U₂)+
    (s^2-q) • (E₃*U₀)+(q*s) • (E₃*U₁)+q^2 • (E₃*U₂)

/-- Symmetric exact division: no root separation is inverted. -/
theorem difference (E₀ E₁ E₂ E₃ U₀ U₁ U₂ : M (R:=R) (ι:=ι)) (l m : R) :
    cubic E₀ E₁ E₂ E₃ l*quadratic U₀ U₁ U₂ m-
      cubic E₀ E₁ E₂ E₃ m*quadratic U₀ U₁ U₂ l =
    (l-m) • bezoutian E₀ E₁ E₂ E₃ U₀ U₁ U₂ (l+m) (l*m) := by
  simp only [cubic, quadratic, bezoutian, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul,
    smul_add, smul_sub, smul_smul]
  module

def rulingConstant (E₀ E₁ E₂ E₃ T₀ T₁ : M (R:=R) (ι:=ι)) (p s₀ : R) : M (R:=R) (ι:=ι) :=
  (E₁-p • E₀+s₀ • E₂+s₀^2 • E₃)*T₀-(1+p*s₀) • (E₀*T₁)

def rulingLinear (E₀ E₁ E₂ E₃ T₀ T₁ : M (R:=R) (ι:=ι)) (p s₀ : R) : M (R:=R) (ι:=ι) :=
  (E₂-p • E₁+p^2 • E₀+s₀ • E₃)*T₁-(1+p*s₀) • (E₃*T₀)

/-- The apparent quadratic term in the root product cancels exactly
for the weighted affine donor coefficients. -/
theorem ruling_affine (E₀ E₁ E₂ E₃ T₀ T₁ : M (R:=R) (ι:=ι)) (p s₀ q : R) :
    bezoutian E₀ E₁ E₂ E₃ T₀ (T₁+p • T₀) (p • T₁) (s₀-p*q) q =
    rulingConstant E₀ E₁ E₂ E₃ T₀ T₁ p s₀+
      q • rulingLinear E₀ E₁ E₂ E₃ T₀ T₁ p s₀ := by
  simp only [bezoutian, rulingConstant, rulingLinear, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul,
    Matrix.smul_mul, smul_add, smul_sub, smul_smul]
  module

theorem weighted_affine (T₀ T₁ : M (R:=R) (ι:=ι)) (p x : R) :
    (1+p*x) • (T₀+x • T₁) = quadratic T₀ (T₁+p • T₀) (p • T₁) x := by
  simp only [quadratic, smul_add, smul_smul]
  module

/-- The exact original ruling relation leaves a single affine matrix
in the root product. This is valid even when the roots coincide. -/
theorem weighted_difference (E₀ E₁ E₂ E₃ T₀ T₁ : M (R:=R) (ι:=ι))
    (p s₀ l m : R) (h : l+m=s₀-p*(l*m)) :
    (1+p*m) • (cubic E₀ E₁ E₂ E₃ l*(T₀+m • T₁))-
      (1+p*l) • (cubic E₀ E₁ E₂ E₃ m*(T₀+l • T₁)) =
    (l-m) • (rulingConstant E₀ E₁ E₂ E₃ T₀ T₁ p s₀+
      (l*m) • rulingLinear E₀ E₁ E₂ E₃ T₀ T₁ p s₀) := by
  rw [← Matrix.mul_smul, ← Matrix.mul_smul, weighted_affine, weighted_affine,
    difference, h, ruling_affine]

end Brent.Paper2.Nonlinear.MatrixCubicBezoutian
