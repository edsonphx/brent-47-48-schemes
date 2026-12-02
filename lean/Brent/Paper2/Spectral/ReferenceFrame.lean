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
