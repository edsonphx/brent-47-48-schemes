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
  fin_cases i <;> fin_cases j <;>
    change -(H0 (flip b) _ _)+ -(H1 (flip b) _ _)=
      -(H0 (flip b) _ _+H1 (flip b) _ _)
  all_goals ring

/-- Both canonical parity blocks have the same explicit determinant. -/
theorem reference_block_det (b : Base K) (g : Fin 2) :
    (gradeBlock (target b.A b.T b.s b.r 0 0) g).det=(sourceDen b)^4/256 := by
  fin_cases g
  · rw [upper_reference_block,Hpoly_reference_det]
  · rw [lower_reference_block,Matrix.det_neg,Fintype.card_fin,
      Hpoly_reference_det]
    simp only [sourceDen,flip,k]
    ring

/-- The canonical source reference is invertible throughout the original
source-denominator open, without an anchor or a separate determinant input. -/
theorem reference_open_of_sourceDen (b : Base K) (h : sourceDen b ≠ 0) :
    unitOpen b.A b.T b.s b.r 0 := by
  intro g
  rw [SmallDet.det4_eq,reference_block_det b g]
  exact div_ne_zero (pow_ne_zero 4 h) (by norm_num)

end Brent.Paper2.Spectral.CanonicalTargets
