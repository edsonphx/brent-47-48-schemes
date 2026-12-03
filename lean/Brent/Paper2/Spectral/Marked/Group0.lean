import Brent.Paper2.CoreData.Section
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ext

/-! Group 0 from canonical.json at the all-ones raw base mark.
Original canonical.json SHA-256:
af51dd10c1415a2b875b91fe3438325b9662802d06cb800ae9bc782d7573ea39
The factor arrays are term-major, with original ordered labels retained. -/
namespace Brent.Paper2.MarkedSpectral
open scoped BigOperators

def labels0 : Fin 8 → Fin 16 := ![3,12,14,15,1,7,8,11]

def a0 : Fin 8 → Fin 8 → Rat := ![![-1/2, 0, 1/2, 0, 0, 0, 0, 0],
    ![1/2, 0, 1/2, 0, 0, 0, 0, 0],
    ![0, 1/2, 0, -1/2, 0, 0, 0, 0],
    ![0, 1/2, 0, 1/2, 0, 0, 0, 0],
    ![1/2, 0, 0, -1/2, 0, 0, 0, 0],
    ![0, -1/2, 1/2, 0, 0, 0, 0, 0],
    ![0, 1/2, 1/2, 0, 0, 0, 0, 0],
    ![1/2, 0, 0, 1/2, 0, 0, 0, 0]]

def b0 : Fin 8 → Fin 8 → Rat := ![![0, 1/2, 0, 0, -1/2, 0, 0, 0],
    ![0, -1/2, 0, 0, -1/2, 0, 0, 0],
    ![1/2, 0, 0, 0, 0, -1/2, 0, 0],
    ![1/2, 0, 0, 0, 0, 1/2, 0, 0],
    ![0, 0, 1/2, 0, 0, 0, 0, -1/2],
    ![0, 0, 0, 1/2, 0, 0, -1/2, 0],
    ![0, 0, 0, -1/2, 0, 0, -1/2, 0],
    ![0, 0, 1/2, 0, 0, 0, 0, 1/2]]

def c0 : Fin 8 → Fin 8 → Rat := ![![1/2, 1/2, -1/2, 0, 0, 0, -1/2, 0],
    ![1/2, 1/2, -1/2, 0, 0, 0, 1/2, 0],
    ![-1/2, 1/2, 0, 1/2, 0, 0, 0, -1/2],
    ![-1/2, 1/2, 0, 1/2, 0, 0, 0, 1/2],
    ![0, 1/2, -1/2, 1/2, 0, -1/2, 0, 0],
    ![-1/2, 0, 1/2, 1/2, -1/2, 0, 0, 0],
    ![-1/2, 0, 1/2, 1/2, 1/2, 0, 0, 0],
    ![0, 1/2, -1/2, 1/2, 0, 1/2, 0, 0]]

def B0 : Matrix (Fin 8) (Fin 8) Rat := fun i j => b0 j i

def BInv0 : Matrix (Fin 8) (Fin 8) Rat := !![0, 1, 0, 0, -1, 0, 0, 0;
    0, -1, 0, 0, -1, 0, 0, 0;
    1, 0, 0, 0, 0, -1, 0, 0;
    1, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 1, 0, 0, 0, 0, -1;
    0, 0, 0, 1, 0, 0, -1, 0;
    0, 0, 0, -1, 0, 0, -1, 0;
    0, 0, 1, 0, 0, 0, 0, 1]

def ref0 : Matrix (Fin 8) (Fin 8) Rat := !![-1/2, 1/2, 0, 1/2, 0, 0, 0, 0;
    -1/4, -1/4, 1/4, 0, 0, 0, 0, 0;
    0, 1/4, -1/4, 1/4, 0, 0, 0, 0;
    1/2, 0, -1/2, -1/2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1/4, 0;
    0, 0, 0, 0, 0, 0, 0, 1/2;
    0, 0, 0, 0, -1/2, 0, 0, 0;
    0, 0, 0, 0, 0, 1/4, 0, 0]

def refInv0 : Matrix (Fin 8) (Fin 8) Rat := !![-2, -4, 0, -2, 0, 0, 0, 0;
    2, -4, -4, 0, 0, 0, 0, 0;
    0, -4, -4, -2, 0, 0, 0, 0;
    -2, 0, 4, -2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -2, 0;
    0, 0, 0, 0, 0, 0, 0, 4;
    0, 0, 0, 0, -4, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0]

def generator0 : Matrix (Fin 8) (Fin 8) Rat := !![0, 0, 0, 0, 0, 3/2, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 3;
    0, 0, 0, 0, 0, 0, 1/2, 0;
    0, 1, 0, 0, 0, 0, 0, 0;
    3/2, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1/2, 0, 0, 0, 0;
    0, 0, 3, 0, 0, 0, 0, 0]

def roots0 : Fin 8 → Rat := ![-1,1,-3/2,3/2,-3,-1/2,1/2,3]

def slice0 (k : Fin 8) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => ∑ s : Fin 8, a0 s k * b0 s i * c0 s j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ref0_binding :
    ∀ i j : Fin 8,
      ref0 i j = slice0 0 i j + 2*slice0 1 i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem generator0_binding :
    ∀ i j : Fin 8,
      (generator0 * ref0) i j =
        slice0 2 i j + 3*slice0 3 i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ref0_inverse_entries :
    ∀ i j : Fin 8,
      (ref0 * refInv0) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j ∧
      (refInv0 * ref0) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem B0_inverse_entries :
    ∀ i j : Fin 8,
      (B0 * BInv0) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j ∧
      (BInv0 * B0) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem generator0_eigenbasis :
    ∀ i j : Fin 8, (generator0 * B0) i j = B0 i j * roots0 j := by
  decide +kernel

theorem roots0_distinct : ∀ i j : Fin 8, i ≠ j → roots0 i ≠ roots0 j := by
  decide +kernel

def refUnit0 : (Matrix (Fin 8) (Fin 8) Rat)ˣ where
  val := ref0
  inv := refInv0
  val_inv := Matrix.ext fun i j => (ref0_inverse_entries i j).1
  inv_val := Matrix.ext fun i j => (ref0_inverse_entries i j).2

def eigenUnit0 : (Matrix (Fin 8) (Fin 8) Rat)ˣ where
  val := B0
  inv := BInv0
  val_inv := Matrix.ext fun i j => (B0_inverse_entries i j).1
  inv_val := Matrix.ext fun i j => (B0_inverse_entries i j).2

theorem diagonalize0 :
    BInv0 * generator0 * B0 = Matrix.diagonal roots0 := by
  have h : generator0 * B0 = B0 * Matrix.diagonal roots0 := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact generator0_eigenbasis i j
  rw [mul_assoc,h,← mul_assoc]
  have hi : BInv0 * B0 = 1 := eigenUnit0.inv_val
  rw [hi,one_mul]

end Brent.Paper2.MarkedSpectral
