import Brent.Paper2.Spectral.Marked.Group0
import Brent.Paper2.Spectral.ReferenceFrame

/-! The actual group 0 reference weights and the second ordered
factor frame. The check binds all entries of the reference, not only
its determinant or a single spectral slice. -/
namespace Brent.Paper2.MarkedSpectral
open Spectral

def weight0 (s : Fin 8) : Rat := a0 s 0 + 2*a0 s 1

theorem weight0_nonzero (s : Fin 8) : weight0 s ≠ 0 := by
  fin_cases s <;> norm_num [weight0,a0]

def weightUnit0 (s : Fin 8) : Ratˣ :=
  Units.mk0 (weight0 s) (weight0_nonzero s)

def C0 : Matrix (Fin 8) (Fin 8) Rat := c0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ref0_factor_entries : ∀ i j : Fin 8,
    ref0 i j = (B0*Matrix.diagonal weight0*C0) i j := by
  decide +kernel

theorem ref0_factor :
    (refUnit0 : Matrix (Fin 8) (Fin 8) Rat) =
      (eigenUnit0 : Matrix (Fin 8) (Fin 8) Rat) *
      Matrix.diagonal (fun s => (weightUnit0 s : Rat))*C0 := by
  ext i j
  exact ref0_factor_entries i j

def rightUnit0 : (Matrix (Fin 8) (Fin 8) Rat)ˣ :=
  ReferenceFrame.rightUnit eigenUnit0 refUnit0 weightUnit0

theorem rightUnit0_val : (rightUnit0 : Matrix (Fin 8) (Fin 8) Rat) = C0 :=
  ReferenceFrame.rightUnit_val eigenUnit0 refUnit0 weightUnit0 C0 ref0_factor

theorem C0_right_inverse : C0 * (↑rightUnit0⁻¹ : Matrix (Fin 8) (Fin 8) Rat) = 1 := by
  rw [← rightUnit0_val]
  simp

theorem recovered_reference0 (i a b : Fin 8) :
    (Projectors.projector eigenUnit0 i * ref0) a b =
      b0 i a * weight0 i * c0 i b :=
  ReferenceFrame.projector_reference_factor eigenUnit0 refUnit0
    weightUnit0 C0 ref0_factor i a b

def firstMatrix0 : Matrix (Fin 8) (Fin 8) Rat := fun i s => a0 s i

theorem actual_flatten0 (k i j : Fin 8) :
    PairedFrames.flatten firstMatrix0 B0 C0 k (i,j) = slice0 k i j :=
  PairedFrames.flatten_entry firstMatrix0 B0 C0 k i j

theorem recover_first0 :
    PairedFrames.flatten firstMatrix0 B0 C0 *
      PairedFrames.pairDual BInv0 (↑rightUnit0⁻¹ : Matrix (Fin 8) (Fin 8) Rat) =
      firstMatrix0 :=
  PairedFrames.recover_factor_matrix firstMatrix0 B0 C0 BInv0
    (↑rightUnit0⁻¹ : Matrix (Fin 8) (Fin 8) Rat)
    eigenUnit0.inv_val C0_right_inverse

end Brent.Paper2.MarkedSpectral
