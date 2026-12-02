import Brent.Paper2.CoreData.Section
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Marked common mode frame 1 of the original aggregate construction.
Data source: aggregate/inputs/canonical.json and parity.json in
DPS48_ambient_marked_reduction.zip. Marked products are checked
entrywise; no numerical determinant routine is trusted. -/
namespace Brent.Paper2.MarkedSpectral

def frame1 : Matrix (Fin 8) (Fin 8) Rat :=
  !![2, -2, 0, 0, 2, 2, 0, 0;
    2, 2, 0, 0, -2, 2, 0, 0;
    0, 0, 2, -2, 0, 0, -2, 2;
    0, 0, 2, 2, 0, 0, -2, -2;
    0, 0, -2, 2, 0, 0, -2, 2;
    2, -2, 0, 0, -2, 2, 0, 0;
    0, 0, 2, -2, 0, 0, -2, -2;
    2, 2, 0, 0, -2, -2, 0, 0]

def frameInv1 : Matrix (Fin 8) (Fin 8) Rat :=
  !![1/4, 0, 0, 0, 0, 0, 0, 1/4;
    0, 1/4, 0, 0, 0, -1/4, 0, 0;
    0, 0, 1/4, 1/4, -1/4, 0, -1/4, 0;
    0, 0, 0, 1/4, 0, 0, -1/4, 0;
    1/4, 0, 0, 0, 0, -1/4, 0, 0;
    0, 1/4, 0, 0, 0, 0, 0, -1/4;
    0, 0, 0, 0, -1/4, 0, -1/4, 0;
    0, 0, 1/4, 0, 0, 0, -1/4, 0]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem frame1_inverse_entries :
    ∀ a b : Fin 8,
      (frame1 * frameInv1) a b = (1 : Matrix (Fin 8) (Fin 8) Rat) a b ∧
      (frameInv1 * frame1) a b = (1 : Matrix (Fin 8) (Fin 8) Rat) a b := by
  decide +kernel

def frameUnit1 : (Matrix (Fin 8) (Fin 8) Rat)ˣ where
  val := frame1
  inv := frameInv1
  val_inv := Matrix.ext fun a b => (frame1_inverse_entries a b).1
  inv_val := Matrix.ext fun a b => (frame1_inverse_entries a b).2

end Brent.Paper2.MarkedSpectral
