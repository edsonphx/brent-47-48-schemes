import Brent.Paper2.Nonlinear.DonorCofactorFrame
import Brent.Paper2.Nonlinear.PolynomialMatrixExtension

/-! Polynomial extension of the original donor words across A=0 and T=0.
Only the original polynomial coefficients are represented; no inverse
or physical source denominator is specialized. -/
namespace Brent.Paper2.Nonlinear.DonorCofactorPolynomialExtension
open PhysicalSource DonorPolynomial DonorSourceFrame DonorCofactorFrame
open PolynomialMatrixExtension
open Spectral.CanonicalTargets (adj4 adj4_eq)
variable {K : Type*} [Field K] [CharZero K]
set_option Elab.async false
set_option maxRecDepth 100000

def atA (b : Base K) (a : K) : Base K := {b with A:=a}
def atT (b : Base K) (t : K) : Base K := {b with T:=t}

@[simp] theorem atA_self (b : Base K) : atA b b.A=b := by cases b; rfl
@[simp] theorem atT_self (b : Base K) : atT b b.T=b := by cases b; rfl

theorem next_atA (b : Base K) (a : K) (h : Fin 4) :
    next (atA b a) h=atA (next b h) a := by
  by_cases hh : h.val<2 <;> simp [next,atA,PhysicalSource.flip,hh]

theorem next_atT (b : Base K) (t : K) (h : Fin 4) :
    next (atT b t) h=atT (next b h) t := by
  by_cases hh : h.val<2 <;> simp [next,atT,PhysicalSource.flip,hh]

macro "donor_polynomial_family" : tactic =>
  `(tactic| repeat' first
    | exact PolynomialMatrixExtension.constant _
    | exact PolynomialMatrixExtension.coordinate
    | apply PolynomialMatrixExtension.add
    | apply PolynomialMatrixExtension.subtract
    | apply PolynomialMatrixExtension.multiply
    | apply PolynomialMatrixExtension.negate
    | apply PolynomialMatrixExtension.power)

/-- The unchanged coefficient formula is polynomial in A. The proof
follows its arithmetic syntax and does not expand its monomials. -/
theorem coefficient_atA (b : Base K) (h : Fin 4) :
    MatrixRepresented (fun a => P (atA b a) h) := by
  apply matrix_of_entries
  intro i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [P,rowWeight,smallH,smallH0,smallH1,graphPoly,atA,flipT,
      G,G0,k,f,W,L,Matrix.of_apply] <;>
    donor_polynomial_family

/-- The unchanged coefficient formula is polynomial in T, including the
original T-sign change in the odd coefficient matrices. -/
theorem coefficient_atT (b : Base K) (h : Fin 4) :
    MatrixRepresented (fun t => P (atT b t) h) := by
  apply matrix_of_entries
  intro i j
  fin_cases h <;> fin_cases i <;> fin_cases j <;>
    simp [P,rowWeight,smallH,smallH0,smallH1,graphPoly,atT,flipT,
      G,G0,k,f,W,L,Matrix.of_apply] <;>
    donor_polynomial_family

theorem word_atA (b : Base K) (h k : Fin 4) :
    MatrixRepresented (fun a => word (atA b a) h k) := by
  simpa only [word,adj4_eq,next_atA] using
    matrix_multiply
      (matrix_multiply (coefficient_atA b h)
        (matrix_adjugate (coefficient_atA (next b h) 1)))
      (coefficient_atA (next b h) k)

theorem word_atT (b : Base K) (h k : Fin 4) :
    MatrixRepresented (fun t => word (atT b t) h k) := by
  simpa only [word,adj4_eq,next_atT] using
    matrix_multiply
      (matrix_multiply (coefficient_atT b h)
        (matrix_adjugate (coefficient_atT (next b h) 1)))
      (coefficient_atT (next b h) k)

/-- A universal reduced-word certificate implies the original global word
identity, including both omitted scalar divisors. -/
theorem word_eq_of_reduced_everywhere (h k : Fin 4)
    (hc : ∀ b : Base K,reducedWord b h k=reducedWord b k h) (b : Base K) :
    word b h k=word b k h := by
  have hT (c : Base K) (ht : c.T≠0) : word c h k=word c k h := by
    have he := matrix_eq_of_nonzero (word_atA c h k) (word_atA c k h)
      (fun a ha => word_eq_of_reduced (atA c a) h k
        (by
          change 2*a*c.T≠0
          exact mul_ne_zero (mul_ne_zero (by norm_num) ha) ht)
        (hc (atA c a))) c.A
    simpa only [atA_self] using he
  have he := matrix_eq_of_nonzero (word_atT b h k) (word_atT b k h)
    (fun t ht => hT (atT b t) ht) b.T
  simpa only [atT_self] using he

end Brent.Paper2.Nonlinear.DonorCofactorPolynomialExtension
