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
    | assumption
    | apply PolynomialMatrixExtension.add
    | apply PolynomialMatrixExtension.subtract
    | apply PolynomialMatrixExtension.multiply
    | apply PolynomialMatrixExtension.negate
    | apply PolynomialMatrixExtension.power
    | exact PolynomialMatrixExtension.coordinate
    | exact PolynomialMatrixExtension.constant _)

-- Certify the component formulas once for any polynomial family of bases.
-- The A and T specializations below then reuse these exact certificates.
private structure BaseRepresented (B : K → Base K) : Prop where
  A : Represented (fun x => (B x).A)
  T : Represented (fun x => (B x).T)
  s : Represented (fun x => (B x).s)
  r : Represented (fun x => (B x).r)
  z : Represented (fun x => (B x).z)
  w : Represented (fun x => (B x).w)

private theorem represented_flipT (B : K → Base K) (hB : BaseRepresented B) :
    BaseRepresented (fun x => flipT (B x)) :=
  ⟨hB.A,negate hB.T,hB.s,hB.r,hB.z,hB.w⟩

private theorem represented_G (B : K → Base K) (hB : BaseRepresented B) :
    Represented (fun x => G (B x)) := by
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  simp only [G,G0,k]
  donor_polynomial_family

private theorem represented_f (B : K → Base K) (hB : BaseRepresented B) :
    Represented (fun x => f (B x)) := by
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  simp only [f]
  donor_polynomial_family

private theorem represented_W (B : K → Base K) (hB : BaseRepresented B) :
    Represented (fun x => W (B x)) := by
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  simp only [W]
  donor_polynomial_family

private theorem represented_L (B : K → Base K) (hB : BaseRepresented B) :
    Represented (fun x => L (B x)) := by
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  simp only [L]
  donor_polynomial_family

private theorem represented_rowWeight (B : K → Base K)
    (hB : BaseRepresented B) (i : Fin 4) :
    Represented (fun x => rowWeight (B x) i) := by
  have hG := represented_G B hB
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  fin_cases i <;> simp [rowWeight] <;> donor_polynomial_family

private theorem represented_graphPoly (B : K → Base K)
    (hB : BaseRepresented B) (h i : Fin 4) :
    Represented (fun x => graphPoly (B x) h i) := by
  have hf := represented_f B hB
  have hW := represented_W B hB
  have hL := represented_L B hB
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  fin_cases h <;> fin_cases i <;>
    simp [graphPoly] <;> donor_polynomial_family

private theorem represented_smallH0 (B : K → Base K) (hB : BaseRepresented B) :
    MatrixRepresented (fun x => smallH0 (B x)) := by
  apply matrix_of_entries
  intro i j
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  fin_cases i <;> fin_cases j <;>
    simp [smallH0,Matrix.of_apply] <;> donor_polynomial_family

private theorem represented_smallH1 (B : K → Base K) (hB : BaseRepresented B) :
    MatrixRepresented (fun x => smallH1 (B x)) := by
  apply matrix_of_entries
  intro i j
  rcases hB with ⟨hA,hT,hs,hr,hz,hw⟩
  fin_cases i <;> fin_cases j <;>
    simp [smallH1,Matrix.of_apply] <;> donor_polynomial_family

private theorem represented_smallH (B : K → Base K)
    (hB : BaseRepresented B) (h : Fin 4) :
    MatrixRepresented (fun x => smallH (B x) h) := by
  fin_cases h
  · simpa only [smallH,ite_true] using represented_smallH0 B hB
  · simpa [smallH] using represented_smallH1 B hB
  · apply matrix_of_entries
    intro i j
    simpa [smallH] using multiply
      (constant (if j=2 then (1 : K) else -1))
      (matrix_entry (represented_smallH0 _ (represented_flipT B hB)) i j)
  · apply matrix_of_entries
    intro i j
    simpa [smallH] using multiply
      (constant (if j=2 then (1 : K) else -1))
      (matrix_entry (represented_smallH1 _ (represented_flipT B hB)) i j)

private theorem coefficient_represented (B : K → Base K)
    (hB : BaseRepresented B) (h : Fin 4) :
    MatrixRepresented (fun x => P (B x) h) := by
  apply matrix_of_entries
  intro i j
  have hrow := represented_rowWeight B hB i
  have hentry := matrix_entry (represented_smallH B hB h) i j
  by_cases hij : i=j
  · simpa only [P,if_pos hij] using
      subtract (multiply hrow hentry) (represented_graphPoly B hB h i)
  · simpa only [P,if_neg hij] using
      subtract (multiply hrow hentry) (constant 0)

/-- The unchanged coefficient formula is polynomial in A. The proof
follows its arithmetic syntax and does not expand its monomials. -/
theorem coefficient_atA (b : Base K) (h : Fin 4) :
    MatrixRepresented (fun a => P (atA b a) h) := by
  exact coefficient_represented (fun a => atA b a)
    ⟨coordinate,constant b.T,constant b.s,constant b.r,constant b.z,constant b.w⟩ h

/-- The unchanged coefficient formula is polynomial in T, including the
original T-sign change in the odd coefficient matrices. -/
theorem coefficient_atT (b : Base K) (h : Fin 4) :
    MatrixRepresented (fun t => P (atT b t) h) := by
  exact coefficient_represented (fun t => atT b t)
    ⟨constant b.A,coordinate,constant b.s,constant b.r,constant b.z,constant b.w⟩ h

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
