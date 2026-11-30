import Brent.Paper2.RelativeClosure
import Brent.Paper2.PolyCertificate
import Brent.Paper2.GraphAlgebra
import Mathlib

/-! The homogeneous coefficient operators in the compatibility proof
are linear systems over the actual function field. This file proves
their exact elimination rule and the denominator-cleared pivot
factorization for the six-word matrix. Actual operator entries and their
certified minors still have to be instantiated. -/
namespace Brent.Paper2.CoefficientClosure

open scoped BigOperators

section Ring
variable {R : Type*} [CommRing R]

/-- A rectangular homogeneous coefficient system with a unit minor
has only the zero coefficient vector. -/
theorem coefficients_zero {ι : Type*} {n : Nat}
    (M : Matrix ι (Fin n) R) (c : Fin n → R)
    (sel : Fin n → ι) (h : M.mulVec c=0)
    (hu : IsUnit (M.submatrix sel id).det) : c=0 := by
  apply Closure.mulVec_zero_of_unit_det (M.submatrix sel id) hu c
  funext i
  simpa [Matrix.mulVec,dotProduct,Matrix.submatrix_apply] using congrFun h (sel i)

theorem linear_combination_zero {ι : Type*} {n : Nat}
    {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix ι (Fin n) R) (c : Fin n → R)
    (sel : Fin n → ι) (h : M.mulVec c=0)
    (hu : IsUnit (M.submatrix sel id).det) (basis : Fin n → S) :
    (∑ i, φ (c i)*basis i)=0 := by
  have hc := coefficients_zero M c sel h hu
  subst c
  simp

/-- If a collection of numerator remainders is explicitly represented
by the coefficient vector, eliminating the vector proves all the exact
identities, over the same coefficient ring. -/
theorem remainders_zero {ι κ : Type*} {n : Nat}
    {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Matrix ι (Fin n) R) (c : Fin n → R)
    (sel : Fin n → ι) (h : M.mulVec c=0)
    (hu : IsUnit (M.submatrix sel id).det)
    (f : κ → S) (basis : κ → Fin n → S)
    (hform : ∀ k, f k=∑ i, φ (c i)*basis k i) :
    f=0 := by
  funext k
  rw [hform]
  exact linear_combination_zero φ M c sel h hu (basis k)

end Ring

section Pivot
variable {F : Type*} [Field F]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Denominator-free pivot equation: d is a nonzero pivot determinant
and K its adjugate. The conclusion is explicit common-column
factorization, not a finite set of sampled rank computations. -/
theorem pivot_factorization
    (P K : Matrix ι ι F) (B : Matrix ι κ F)
    {ρ : Type*} (C : Matrix ρ ι F) (E : Matrix ρ κ F)
    (d : F) (hd : d≠0)
    (hPK : P*K=d • (1 : Matrix ι ι F))
    (hcleared : C*K*B=d • E) :
    ∃ X : Matrix ι κ F, P*X=B ∧ C*X=E := by
  let X := d⁻¹ • (K*B)
  refine ⟨X,?_,?_⟩
  · calc
      P*X = d⁻¹ • ((P*K)*B) := by
        simp [X,Matrix.mul_smul,Matrix.mul_assoc]
      _ = B := by
        rw [hPK,Matrix.smul_mul,Matrix.one_mul,smul_smul,inv_mul_cancel₀ hd,one_smul]
  · calc
      C*X = d⁻¹ • ((C*K)*B) := by
        simp [X,Matrix.mul_smul,Matrix.mul_assoc]
      _ = E := by rw [hcleared,smul_smul,inv_mul_cancel₀ hd,one_smul]

/-- The common total fixes the change of frame if its flattening
admits a right inverse. This is the precise uniqueness used in descent
from the relative divisor to the absolute image. -/
theorem frame_unique {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    (T : Matrix a b F) (U : Matrix b a F)
    (V W : Matrix a a F) (hTU : T*U=1)
    (h : V*T=W*T) : V=W := by
  calc
    V = V*(T*U) := by simp [hTU]
    _ = (V*T)*U := by rw [Matrix.mul_assoc]
    _ = (W*T)*U := by rw [h]
    _ = W := by rw [Matrix.mul_assoc,hTU,Matrix.mul_one]

end Pivot

section TwoRoots
variable {F : Type*} [Field F]

/-- Root-free change of the even receiving coordinates.
No choice of an ordering of the two roots survives in the answer. -/
theorem two_root_coordinates (a b l m : F) (h : m-l≠0) :
    (m*(a+l*b)-l*(a+m*b))/(m-l)=a ∧
    (m^2*(a+l*b)-l^2*(a+m*b))/(m-l)=a*(l+m)+b*l*m ∧
    ((a+m*b)-(a+l*b))/(m-l)=b := by
  constructor
  · apply (div_eq_iff h).mpr
    ring
  constructor <;> apply (div_eq_iff h).mpr <;> ring

end TwoRoots
end Brent.Paper2.CoefficientClosure
