import Brent.Paper2.Nonlinear.DonorPolynomialData
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Bind the reduced donor to the original physical coefficients by
reusing the checked even-source factorization. Only the sixteen graph
diagonal entries require rational normalization; the off-diagonal
source entries are transported as opaque matrix coefficients. -/
namespace Brent.Paper2.Nonlinear.DonorPolynomial
open PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem smallH0_factor (b : Base K) (i j : Fin 4) :
    evenRow b i*smallH0 b i j*evenColumn b j=8*H0 b i j := by
  have h := congrArg (fun M : M4 (K:=K) => M i j) (H_reduced_factor b 1 0)
  simp only [one_smul,zero_smul,add_zero,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_mul,Matrix.mul_diagonal] at h
  linear_combination -8*h

private theorem smallH1_factor (b : Base K) (i j : Fin 4) :
    evenRow b i*smallH1 b i j*evenColumn b j=8*H1 b i j := by
  have h := congrArg (fun M : M4 (K:=K) => M i j) (H_reduced_factor b 0 1)
  simp only [one_smul,zero_smul,zero_add,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_mul,Matrix.mul_diagonal] at h
  linear_combination -8*h

private theorem evenRow_flipT (b : Base K) (i : Fin 4) :
    evenRow (flipT b) i=(if i=3 then -1 else 1)*evenRow b i := by
  fin_cases i <;> simp [evenRow,flipT,k] <;> ring

private theorem evenColumn_flipT (b : Base K) (j : Fin 4) :
    evenColumn (flipT b) j=evenColumn b j := by
  fin_cases j <;> simp [evenColumn,flipT,k]

/-- Recover all four polynomial source slices from the two checked
even factorizations and the prescribed physical signs. -/
theorem smallH_factor (b : Base K) (h i j : Fin 4) :
    evenRow b i*smallH b h i j*evenColumn b j=8*Hpoly b h i j := by
  fin_cases h
  · simpa [smallH,Hpoly] using smallH0_factor b i j
  · simpa [smallH,Hpoly] using smallH1_factor b i j
  · have h := smallH0_factor (flipT b) i j
    rw [evenRow_flipT,evenColumn_flipT] at h
    fin_cases i <;> fin_cases j <;>
      simp [smallH,Hpoly,oddSign,columnSign] at h ⊢ <;>
      first | linear_combination h | linear_combination -h
  · have h := smallH1_factor (flipT b) i j
    rw [evenRow_flipT,evenColumn_flipT] at h
    fin_cases i <;> fin_cases j <;>
      simp [smallH,Hpoly,oddSign,columnSign] at h ⊢ <;>
      first | linear_combination h | linear_combination -h

theorem rowWeight_factor (b : Base K) (i : Fin 4) :
    rowScale b i*rowWeight b i=graphDen b*evenRow b i := by
  fin_cases i <;> simp [rowScale,rowWeight,graphDen,evenRow] <;> ring

private theorem source_part_binding (b : Base K) (u : UnitOpen b)
    (h i j : Fin 4) :
    rowScale b i*(rowWeight b i*smallH b h i j)*colScale b j=
      denominator b*H b h i j := by
  change rowScale b i*(rowWeight b i*smallH b h i j)*evenColumn b j=_
  calc
    _ = (rowScale b i*rowWeight b i)*(smallH b h i j*evenColumn b j) := by ring
    _ = graphDen b*(evenRow b i*smallH b h i j*evenColumn b j) := by
      rw [rowWeight_factor]
      ring
    _ = graphDen b*(8*Hpoly b h i j) := by rw [smallH_factor]
    _ = denominator b*H b h i j := by
      simp only [denominator,H]
      field_simp [sourceDen_ne_zero b u]
      <;> ring

/-- The diagonal graph correction is cleared independently from the
physical H matrices, so their large entries are never expanded here. -/
theorem graph_part_binding (b : Base K) (u : UnitOpen b) (h i : Fin 4) :
    rowScale b i*graphPoly b h i*colScale b i=denominator b*E b h i := by
  have hk : k b≠0 := u.k
  fin_cases h <;> fin_cases i <;>
    simp [rowScale,colScale,graphPoly,denominator,graphDen,E,Eraw,
      columnSign,sourceDen] <;>
    (try simp only [show b.A+b.T^2=k b from rfl]) <;>
    field_simp [u.A,u.T,u.A1,hk,u.sr,u.sr1,u.G,u.wz,u.z2,u.w,u.z1] <;>
    ring

/-- Exact original donor binding, with no change to its coefficients,
denominators, or source-open hypotheses. -/
theorem reduced_binding (b : Base K) (u : UnitOpen b) (h i j : Fin 4) :
    rowScale b i*P b h i j*colScale b j=denominator b*donor b h i j := by
  have hH := source_part_binding b u h i j
  by_cases hij : i=j
  · subst j
    have hE := graph_part_binding b u h i
    simp only [P,donor,Matrix.sub_apply,diag,ite_true]
    linear_combination hH-hE
  · simp only [P,hij,if_false,sub_zero,donor,Matrix.sub_apply,diag]
    exact hH

end Brent.Paper2.Nonlinear.DonorPolynomial
