import Brent.Paper2.Spectral.RootPolynomial
import Brent.Paper2.Spectral.Projectors
import Mathlib.Data.Matrix.Basic

/-! Polynomial functional calculus commutes with reduction and with
conjugation. The polynomial evaluation itself is the ring-valued
one; no eigenvector selection or field diagonalization is hidden. -/
namespace Brent.Paper2.Spectral.MatrixPolynomial
open Polynomial

variable {R S I : Type*} [CommRing R] [CommRing S]
  [Fintype I] [DecidableEq I]

theorem map_aeval (f : R →+* S) (G : Matrix I I R) (p : Polynomial R) :
    (Polynomial.aeval G p).map f =
      Polynomial.aeval (G.map f) (p.map f) := by
  change f.mapMatrix (Polynomial.aeval G p) =
    Polynomial.aeval (f.mapMatrix G) (p.map f)
  apply Polynomial.map_aeval_eq_aeval_map
  ext r i j
  by_cases h : i=j <;> simp [RingHom.comp_apply,Matrix.algebraMap_matrix_apply,h]

def conjugation (B : (Matrix I I R)ˣ) : Matrix I I R →+* Matrix I I R where
  toFun M := (B : Matrix I I R)*M*(↑B⁻¹ : Matrix I I R)
  map_zero' := by simp
  map_one' := by simp
  map_add' M N := by simp [mul_add,add_mul]
  map_mul' M N := by
    calc
      _ = (B : Matrix I I R)*M*
        ((↑B⁻¹ : Matrix I I R)*(B : Matrix I I R))*N*(↑B⁻¹ : Matrix I I R) := by
          simp [mul_assoc]
      _ = _ := by noncomm_ring

theorem conjugation_scalar (B : (Matrix I I R)ˣ) (r : R) :
    conjugation B (algebraMap R (Matrix I I R) r) =
      algebraMap R (Matrix I I R) r := by
  change (B : Matrix I I R)*algebraMap R (Matrix I I R) r*
      (↑B⁻¹ : Matrix I I R)=_
  rw [← Algebra.commutes r (B : Matrix I I R),mul_assoc]
  simp

theorem conjugation_aeval (B : (Matrix I I R)ˣ) (G : Matrix I I R)
    (p : Polynomial R) :
    conjugation B (Polynomial.aeval G p) =
      Polynomial.aeval (conjugation B G) p := by
  have h : (algebraMap R (Matrix I I R)).comp (RingHom.id R) =
      (conjugation B).comp (algebraMap R (Matrix I I R)) := by
    apply RingHom.ext
    intro r
    exact (conjugation_scalar B r).symm
  simpa using Polynomial.map_aeval_eq_aeval_map h p G

theorem aeval_diagonal (μ : I → R) (p : Polynomial R) :
    Polynomial.aeval (Matrix.diagonal μ) p =
      Matrix.diagonal (fun i => p.eval (μ i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,hp,hq]
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,Polynomial.eval_add,h]
  | monomial n r =>
    rw [Polynomial.aeval_monomial]
    ext i j
    by_cases h : i=j
    · subst j
      simp [Matrix.algebraMap_eq_diagonalRingHom,Matrix.diagonal_pow,
        Matrix.diagonal_mul,Polynomial.eval_monomial]
    · simp [Matrix.algebraMap_eq_diagonalRingHom,Matrix.diagonal_pow,
        Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Polynomial.eval_monomial,h]

theorem aeval_of_diagonalization (G : Matrix I I R)
    (B : (Matrix I I R)ˣ) (μ : I → R)
    (h : (↑B⁻¹ : Matrix I I R)*G*(B : Matrix I I R)=Matrix.diagonal μ)
    (p : Polynomial R) :
    Polynomial.aeval G p =
      (B : Matrix I I R)*Matrix.diagonal (fun i => p.eval (μ i))*
        (↑B⁻¹ : Matrix I I R) := by
  have hg : conjugation B (Matrix.diagonal μ)=G := by
    change (B : Matrix I I R)*Matrix.diagonal μ*(↑B⁻¹ : Matrix I I R)=G
    rw [← h]
    simp [mul_assoc]
  have hh := conjugation_aeval B (Matrix.diagonal μ) p
  rw [hg,aeval_diagonal] at hh
  exact hh.symm

end Brent.Paper2.Spectral.MatrixPolynomial
