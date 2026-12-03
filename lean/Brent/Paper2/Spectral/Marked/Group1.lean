import Brent.Paper2.CoreData.Section
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ext

/-! Group 1 from canonical.json at the all-ones raw base mark.
Original canonical.json SHA-256:
af51dd10c1415a2b875b91fe3438325b9662802d06cb800ae9bc782d7573ea39
The factor arrays are term-major, with original ordered labels retained. -/
namespace Brent.Paper2.MarkedSpectral
open scoped BigOperators

def labels1 : Fin 8 → Fin 16 := ![0,4,10,13,2,5,6,9]

def a1 : Fin 8 → Fin 8 → Rat := ![![0, 0, 0, 0, 1/2, 0, 1/2, 0],
    ![0, 0, 0, 0, 0, 1/2, 0, 1/2],
    ![0, 0, 0, 0, 0, 1/2, 0, -1/2],
    ![0, 0, 0, 0, 1/2, 0, -1/2, 0],
    ![0, 0, 0, 0, 0, 1/2, -1/2, 0],
    ![0, 0, 0, 0, 1/2, 0, 0, -1/2],
    ![0, 0, 0, 0, 1/2, 0, 0, 1/2],
    ![0, 0, 0, 0, 0, 1/2, 1/2, 0]]

def b1 : Fin 8 → Fin 8 → Rat := ![![1/2, 0, 0, 0, 1/2, 0, 0, 0],
    ![0, 1/2, 0, 0, 0, 1/2, 0, 0],
    ![0, 1/2, 0, 0, 0, -1/2, 0, 0],
    ![1/2, 0, 0, 0, -1/2, 0, 0, 0],
    ![0, 0, 1/2, 0, 0, 0, 1/2, 0],
    ![0, 0, 0, 1/2, 0, 0, 0, 1/2],
    ![0, 0, 0, 1/2, 0, 0, 0, -1/2],
    ![0, 0, 1/2, 0, 0, 0, -1/2, 0]]

def c1 : Fin 8 → Fin 8 → Rat := ![![1/2, 0, 0, 0, 1/2, 0, 0, 0],
    ![0, 1/2, 0, 0, 0, 1/2, 0, 0],
    ![0, 1/2, 0, 0, 0, -1/2, 0, 0],
    ![1/2, 0, 0, 0, -1/2, 0, 0, 0],
    ![0, 0, 1/2, 0, 0, 0, 1/2, 0],
    ![0, 0, 0, 1/2, 0, 0, 0, 1/2],
    ![0, 0, 0, 1/2, 0, 0, 0, -1/2],
    ![0, 0, 1/2, 0, 0, 0, -1/2, 0]]

def B1 : Matrix (Fin 8) (Fin 8) Rat := fun i j => b1 j i

def BInv1 : Matrix (Fin 8) (Fin 8) Rat := !![1, 0, 0, 0, 1, 0, 0, 0;
    0, 1, 0, 0, 0, 1, 0, 0;
    0, 1, 0, 0, 0, -1, 0, 0;
    1, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 1, 0;
    0, 0, 0, 1, 0, 0, 0, 1;
    0, 0, 0, 1, 0, 0, 0, -1;
    0, 0, 1, 0, 0, 0, -1, 0]

def ref1 : Matrix (Fin 8) (Fin 8) Rat := !![1/4, 0, 0, 0, 0, 0, 0, 0;
    0, 1/2, 0, 0, 0, 0, 0, 0;
    0, 0, 1/2, 0, 0, 0, 0, 0;
    0, 0, 0, 1/4, 0, 0, 0, 0;
    0, 0, 0, 0, 1/4, 0, 0, 0;
    0, 0, 0, 0, 0, 1/2, 0, 0;
    0, 0, 0, 0, 0, 0, 1/2, 0;
    0, 0, 0, 0, 0, 0, 0, 1/4]

def refInv1 : Matrix (Fin 8) (Fin 8) Rat := !![4, 0, 0, 0, 0, 0, 0, 0;
    0, 2, 0, 0, 0, 0, 0, 0;
    0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 4, 0, 0, 0, 0;
    0, 0, 0, 0, 4, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, 0, 0, 0, 0, 2, 0;
    0, 0, 0, 0, 0, 0, 0, 4]

def generator1 : Matrix (Fin 8) (Fin 8) Rat := !![0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 3/2, 0, 0;
    0, 0, 0, 0, 0, 0, -1/2, 0;
    0, 0, 0, 0, 0, 0, 0, -3;
    1, 0, 0, 0, 0, 0, 0, 0;
    0, 3/2, 0, 0, 0, 0, 0, 0;
    0, 0, -1/2, 0, 0, 0, 0, 0;
    0, 0, 0, -3, 0, 0, 0, 0]

def roots1 : Fin 8 → Rat := ![1,3/2,-3/2,-1,-1/2,-3,3,1/2]

def slice1 (k : Fin 8) : Matrix (Fin 8) (Fin 8) Rat :=
  fun i j => ∑ s : Fin 8, a1 s k * b1 s i * c1 s j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ref1_binding :
    ∀ i j : Fin 8,
      ref1 i j = slice1 4 i j + 2*slice1 5 i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem generator1_binding :
    ∀ i j : Fin 8,
      (generator1 * ref1) i j =
        slice1 6 i j + 3*slice1 7 i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem ref1_inverse_entries :
    ∀ i j : Fin 8,
      (ref1 * refInv1) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j ∧
      (refInv1 * ref1) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem B1_inverse_entries :
    ∀ i j : Fin 8,
      (B1 * BInv1) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j ∧
      (BInv1 * B1) i j = (1 : Matrix (Fin 8) (Fin 8) Rat) i j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem generator1_eigenbasis :
    ∀ i j : Fin 8, (generator1 * B1) i j = B1 i j * roots1 j := by
  decide +kernel

theorem roots1_distinct : ∀ i j : Fin 8, i ≠ j → roots1 i ≠ roots1 j := by
  decide +kernel

def refUnit1 : (Matrix (Fin 8) (Fin 8) Rat)ˣ where
  val := ref1
  inv := refInv1
  val_inv := Matrix.ext fun i j => (ref1_inverse_entries i j).1
  inv_val := Matrix.ext fun i j => (ref1_inverse_entries i j).2

def eigenUnit1 : (Matrix (Fin 8) (Fin 8) Rat)ˣ where
  val := B1
  inv := BInv1
  val_inv := Matrix.ext fun i j => (B1_inverse_entries i j).1
  inv_val := Matrix.ext fun i j => (B1_inverse_entries i j).2

theorem diagonalize1 :
    BInv1 * generator1 * B1 = Matrix.diagonal roots1 := by
  have h : generator1 * B1 = B1 * Matrix.diagonal roots1 := by
    ext i j
    rw [Matrix.mul_diagonal]
    exact generator1_eigenbasis i j
  rw [mul_assoc,h,← mul_assoc]
  have hi : BInv1 * B1 = 1 := eigenUnit1.inv_val
  rw [hi,one_mul]

end Brent.Paper2.MarkedSpectral
