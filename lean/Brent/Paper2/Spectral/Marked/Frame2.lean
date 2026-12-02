import Brent.Paper2.CoreData.Section
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! Marked common mode frame 2 of the original aggregate construction.
Data source: aggregate/inputs/canonical.json and parity.json in
DPS48_ambient_marked_reduction.zip. Marked products are checked
entrywise; no numerical determinant routine is trusted. -/
namespace Brent.Paper2.MarkedSpectral

def frame2 : Matrix (Fin 8) (Fin 8) Rat :=
  !![0, 2, 0, 0, 0, 2, 0, 0;
    2, -2, 0, 2, 0, 0, 0, 2;
    -2, 0, 0, 0, -2, 0, 0, 0;
    0, 0, 0, 2, 0, 0, 0, -2;
    0, -2, -2, 2, 0, 2, 0, 0;
    1, 1, 1, -1, 1, -1, 1, 1;
    -1, 1, -1, -1, -1, 1, -1, -1;
    -1, 1, 1, -1, -1, 1, 1, -1]

def frameInv2 : Matrix (Fin 8) (Fin 8) Rat :=
  !![-1/4, 1/2, -1/4, 1/4, 0, 1/2, 3/4, 1/4;
    1/4, 0, 1/4, 1/4, 0, 1/2, 1/4, -1/4;
    1/4, 0, -1/4, -1/4, -1/2, -1, -3/4, 1/4;
    1/4, 0, 1/4, 1/4, 0, 0, -1/4, -1/4;
    1/4, -1/2, -1/4, -1/4, 0, -1/2, -3/4, -1/4;
    1/4, 0, -1/4, -1/4, 0, -1/2, -1/4, 1/4;
    -1/4, 0, 1/4, 1/4, 1/2, 1, 1/4, 1/4;
    1/4, 0, 1/4, -1/4, 0, 0, -1/4, -1/4]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem frame2_inverse_entries :
    ∀ a b : Fin 8,
      (frame2 * frameInv2) a b = (1 : Matrix (Fin 8) (Fin 8) Rat) a b ∧
      (frameInv2 * frame2) a b = (1 : Matrix (Fin 8) (Fin 8) Rat) a b := by
  decide +kernel

def frameUnit2 : (Matrix (Fin 8) (Fin 8) Rat)ˣ where
  val := frame2
  inv := frameInv2
  val_inv := Matrix.ext fun a b => (frame2_inverse_entries a b).1
  inv_val := Matrix.ext fun a b => (frame2_inverse_entries a b).2

end Brent.Paper2.MarkedSpectral
