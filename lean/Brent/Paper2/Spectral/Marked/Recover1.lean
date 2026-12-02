import Brent.Paper2.Spectral.Marked.Group1
import Brent.Paper2.Spectral.ReferenceFrame

/-! The actual group 1 reference weights and the second ordered
factor frame. The check binds all entries of the reference, not only
its determinant or a single spectral slice. -/
namespace Brent.Paper2.MarkedSpectral
open Spectral

def weight1 (s : Fin 8) : Rat := a1 s 4 + 2*a1 s 5

theorem weight1_nonzero (s : Fin 8) : weight1 s ≠ 0 := by
  fin_cases s <;> norm_num [weight1,a1]

def weightUnit1 (s : Fin 8) : Ratˣ :=
  Units.mk0 (weight1 s) (weight1_nonzero s)

def C1 : Matrix (Fin 8) (Fin 8) Rat := c1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ref1_factor_entries : ∀ i j : Fin 8,
    ref1 i j = (B1*Matrix.diagonal weight1*C1) i j := by
  decide +kernel

theorem ref1_factor :
    (refUnit1 : Matrix (Fin 8) (Fin 8) Rat) =
      (eigenUnit1 : Matrix (Fin 8) (Fin 8) Rat) *
      Matrix.diagonal (fun s => (weightUnit1 s : Rat))*C1 := by
  ext i j
  exact ref1_factor_entries i j

def rightUnit1 : (Matrix (Fin 8) (Fin 8) Rat)ˣ :=
  ReferenceFrame.rightUnit eigenUnit1 refUnit1 weightUnit1

theorem rightUnit1_val : (rightUnit1 : Matrix (Fin 8) (Fin 8) Rat) = C1 :=
  ReferenceFrame.rightUnit_val eigenUnit1 refUnit1 weightUnit1 C1 ref1_factor

theorem C1_right_inverse : C1 * (↑rightUnit1⁻¹ : Matrix (Fin 8) (Fin 8) Rat) = 1 := by
  rw [← rightUnit1_val]
  simp

theorem recovered_reference1 (i a b : Fin 8) :
    (Projectors.projector eigenUnit1 i * ref1) a b =
      b1 i a * weight1 i * c1 i b :=
  ReferenceFrame.projector_reference_factor eigenUnit1 refUnit1
    weightUnit1 C1 ref1_factor i a b

def firstMatrix1 : Matrix (Fin 8) (Fin 8) Rat := fun i s => a1 s i

theorem actual_flatten1 (k i j : Fin 8) :
    PairedFrames.flatten firstMatrix1 B1 C1 k (i,j) = slice1 k i j :=
  PairedFrames.flatten_entry firstMatrix1 B1 C1 k i j

theorem recover_first1 :
    PairedFrames.flatten firstMatrix1 B1 C1 *
      PairedFrames.pairDual BInv1 (↑rightUnit1⁻¹ : Matrix (Fin 8) (Fin 8) Rat) =
      firstMatrix1 :=
  PairedFrames.recover_factor_matrix firstMatrix1 B1 C1 BInv1
    (↑rightUnit1⁻¹ : Matrix (Fin 8) (Fin 8) Rat)
    eigenUnit1.inv_val C1_right_inverse

end Brent.Paper2.MarkedSpectral
