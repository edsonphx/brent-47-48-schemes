import Brent.Paper2.Nonlinear.EvenPencilDeterminant
import Brent.Paper2.Spectral.CanonicalTargets

/-! The exact determinant of the original canonical even reference.
The source gauge is retained, and its only unit condition is the visible
source denominator. This replaces an additional reference-determinant
hypothesis by a generic characteristic-zero physical identity. -/
namespace Brent.Paper2.Spectral.CanonicalTargets
open Nonlinear PhysicalSource
variable {K : Type*} [Field K] [CharZero K]

private theorem upper_reference_block (b : Base K) :
    gradeBlock (target b.A b.T b.s b.r 0 0) 0=H0 b+H1 b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem lower_reference_block (b : Base K) :
    gradeBlock (target b.A b.T b.s b.r 0 0) 1= -(H0 (flip b)+H1 (flip b)) := by
  ext i j
  have he : gradeBlock (target b.A b.T b.s b.r 0 0) 1 i j=
      -(H0 (flip b) i j)+ -(H1 (flip b) i j) := by
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  change -(H0 (flip b) i j)+ -(H1 (flip b) i j)=
    -(H0 (flip b) i j+H1 (flip b) i j)
  exact (neg_add _ _).symm

/-- Both canonical parity blocks have the same explicit determinant. -/
theorem reference_block_det (b : Base K) (g : Fin 2) :
    (gradeBlock (target b.A b.T b.s b.r 0 0) g).det=(sourceDen b)^4/256 := by
  fin_cases g
  · change (gradeBlock (target b.A b.T b.s b.r 0 0) (0 : Fin 2)).det = _
    rw [upper_reference_block b,Hpoly_reference_det]
  · change (gradeBlock (target b.A b.T b.s b.r 0 0) (1 : Fin 2)).det = _
    rw [lower_reference_block b,Matrix.det_neg,Fintype.card_fin,
      Hpoly_reference_det]
    have hf : sourceDen (flip b)= -sourceDen b := by
      simp [sourceDen,PhysicalSource.flip,k]
      ring
    rw [hf]
    have hp : (-sourceDen b)^4=(sourceDen b)^4 := by ring
    rw [hp]
    norm_num

/-- The canonical source reference is invertible throughout the original
source-denominator open, without an anchor or a separate determinant input. -/
theorem reference_open_of_sourceDen (b : Base K) (h : sourceDen b ≠ 0) :
    unitOpen b.A b.T b.s b.r 0 := by
  intro g
  rw [SmallDet.det4_eq,reference_block_det b g]
  exact div_ne_zero (pow_ne_zero 4 h) (by norm_num)

end Brent.Paper2.Spectral.CanonicalTargets
