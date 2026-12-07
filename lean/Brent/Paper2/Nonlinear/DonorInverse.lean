import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Ring

/-! Corrected inverse and the two quadratic remainder coefficients
in the original donor division certificate. -/
namespace Brent.Paper2.Nonlinear.DonorInverse

variable {R : Type*} [CommRing R]

theorem numerator (X x c A : R) :
    (X+x)*(X-c-x)=(X^2-c*X-A)-(x^2+c*x-A) := by ring

theorem inverse {K : Type*} [Field K] (X x c A : K)
    (hx : x^2+c*x-A=0) (hu : X^2-c*X-A≠0) :
    (X+x)⁻¹=(X-c-x)/(X^2-c*X-A) := by
  have h := numerator X x c A
  rw [hx,sub_zero] at h
  have hn : X+x≠0 := by
    intro hz
    rw [hz,zero_mul] at h
    exact hu h.symm
  apply (eq_div_iff hu).mpr
  rw [← h,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem coefficient_product (A c α β Z₀ Z₁ x : R)
    (hx : x*x+c*x-A=0) :
    (α+β*x)*(Z₀+x*Z₁) =
      (α*Z₀+A*β*Z₁)+x*(β*Z₀+(α-c*β)*Z₁) := by
  have hx' : x*x=A-c*x := eq_sub_iff_add_eq.mpr (sub_eq_zero.mp hx)
  calc
    (α+β*x)*(Z₀+x*Z₁) =
        α*Z₀+x*(β*Z₀+α*Z₁)+(β*Z₁)*(x*x) := by ring
    _ = α*Z₀+x*(β*Z₀+α*Z₁)+(β*Z₁)*(A-c*x) := by rw [hx']
    _ = (α*Z₀+A*β*Z₁)+x*(β*Z₀+(α-c*β)*Z₁) := by ring

theorem division_numerators (A c α β Z₀ Z₁ : R) :
    let w := α-c*β
    let B := β*Z₀+w*Z₁
    let D := α*Z₀+A*β*Z₁
    D-c*B=w*Z₀+(A*β-c*w)*Z₁ := by
  dsimp
  ring

end Brent.Paper2.Nonlinear.DonorInverse
