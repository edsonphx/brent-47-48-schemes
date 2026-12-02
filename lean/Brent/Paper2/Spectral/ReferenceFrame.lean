import Brent.Paper2.Spectral.Projectors
import Brent.Paper2.Spectral.PairedFrames

/-! A factorized unit reference with unit weights gives the second
paired frame as an actual unit. This connects spectral recovery to the
rank test and retains the original ordered columns. -/
namespace Brent.Paper2.Spectral.ReferenceFrame

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

def diagonalUnit (w : I → Rˣ) : (Matrix I I R)ˣ where
  val := Matrix.diagonal (fun i => (w i : R))
  inv := Matrix.diagonal (fun i => (↑(w i)⁻¹ : R))
  val_inv := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.diagonal_mul]
    · simp [Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply,h]
  inv_val := by
    ext i j
    by_cases h : i=j
    · subst j; simp [Matrix.diagonal_mul]
    · simp [Matrix.diagonal_mul,Matrix.diagonal_apply_ne _ h,Matrix.one_apply,h]

def rightUnit (B Ref : (Matrix I I R)ˣ) (w : I → Rˣ) :
    (Matrix I I R)ˣ := (B * diagonalUnit w)⁻¹ * Ref

theorem rightUnit_val (B Ref : (Matrix I I R)ˣ) (w : I → Rˣ)
    (C : Matrix I I R)
    (h : (Ref : Matrix I I R) =
      (B : Matrix I I R)*Matrix.diagonal (fun i => (w i : R))*C) :
    (rightUnit B Ref w : Matrix I I R) = C := by
  change (↑(B * diagonalUnit w)⁻¹ : Matrix I I R) *
    (Ref : Matrix I I R) = C
  have hh : (Ref : Matrix I I R) = (↑(B * diagonalUnit w) : Matrix I I R)*C := h
  rw [hh,← mul_assoc]
  simp only [Units.inv_mul,one_mul]

theorem reference_rows (B Ref : (Matrix I I R)ˣ) (w : I → Rˣ)
    (C : Matrix I I R)
    (h : (Ref : Matrix I I R) =
      (B : Matrix I I R)*Matrix.diagonal (fun i => (w i : R))*C) :
    (↑B⁻¹ : Matrix I I R)*(Ref : Matrix I I R) =
      Matrix.diagonal (fun i => (w i : R))*C := by
  rw [h]
  calc
    _ = ((↑B⁻¹ : Matrix I I R)*(B : Matrix I I R))*
        Matrix.diagonal (fun i => (w i : R))*C := by noncomm_ring
    _ = _ := by simp

/-- Normalizing a factorized slice divides each diagonal coefficient
by its original reference weight. The second factor is recovered
from the reference identity itself. -/
theorem normalized_slice (B Ref : (Matrix I I R)ˣ) (w : I → Rˣ)
    (C : Matrix I I R)
    (h : (Ref : Matrix I I R) =
      (B : Matrix I I R)*Matrix.diagonal (fun i => (w i : R))*C)
    (a : I → R) :
    (↑B⁻¹ : Matrix I I R)*
      ((B : Matrix I I R)*Matrix.diagonal a*C)*
      (↑Ref⁻¹ : Matrix I I R)*(B : Matrix I I R) =
        Matrix.diagonal (fun i => a i*(↑(w i)⁻¹ : R)) := by
  have hC : C = (↑(diagonalUnit w)⁻¹ : Matrix I I R)*
      ((↑B⁻¹ : Matrix I I R)*(Ref : Matrix I I R)) := by
    rw [reference_rows B Ref w C h]
    change C = (↑(diagonalUnit w)⁻¹ : Matrix I I R)*
      ((diagonalUnit w : Matrix I I R)*C)
    rw [Units.inv_mul_cancel_left]
  calc
    _ = Matrix.diagonal a*(↑(diagonalUnit w)⁻¹ : Matrix I I R) := by
      rw [hC]
      simp only [mul_assoc,Units.inv_mul_cancel_left,Units.mul_inv_cancel_left,
        Units.inv_mul,mul_one]
    _ = _ := by
      change Matrix.diagonal a*Matrix.diagonal (fun i => (↑(w i)⁻¹ : R)) = _
      exact Matrix.diagonal_mul_diagonal _ _

/-- Multiplying the normalized diagonal by its original weight, and
dividing the corresponding reference row by that same weight,
recovers both factors exactly. -/
theorem weighted_entries (B Ref : (Matrix I I R)ˣ) (w : I → Rˣ)
    (C : Matrix I I R)
    (h : (Ref : Matrix I I R) =
      (B : Matrix I I R)*Matrix.diagonal (fun i => (w i : R))*C)
    (a : I → R) (s k : I) :
    (((↑B⁻¹ : Matrix I I R)*
      ((B : Matrix I I R)*Matrix.diagonal a*C)*
      (↑Ref⁻¹ : Matrix I I R)*(B : Matrix I I R)) s s *
      (w s : R) = a s) ∧
    ((↑B⁻¹ : Matrix I I R)*(Ref : Matrix I I R)) s k *
      (↑(w s)⁻¹ : R) = C s k := by
  constructor
  · rw [normalized_slice B Ref w C h a,Matrix.diagonal_apply_eq]
    simp only [mul_assoc,Units.inv_mul,mul_one]
  · rw [reference_rows B Ref w C h,Matrix.diagonal_mul]
    rw [mul_right_comm,Units.mul_inv,one_mul]

theorem projector_reference_factor (B Ref : (Matrix I I R)ˣ)
    (w : I → Rˣ) (C : Matrix I I R)
    (h : (Ref : Matrix I I R) =
      (B : Matrix I I R)*Matrix.diagonal (fun i => (w i : R))*C)
    (i a b : I) :
    (Projectors.projector B i*(Ref : Matrix I I R)) a b =
      (B : Matrix I I R) a i * (w i : R) * C i b := by
  rw [Projectors.projector_reference_entry,reference_rows B Ref w C h,
    Matrix.diagonal_mul]
  ring

end Brent.Paper2.Spectral.ReferenceFrame
