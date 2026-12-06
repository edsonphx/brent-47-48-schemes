import Brent.Paper2.Residual.GradedSpectralCoordinates

/-! Exact grading descent through the original matrix lift.

If a matrix over the common source ring becomes graded under an
injective map, its forbidden entries are already zero in that ring.
They therefore remain zero under every second ring map. This uses no
converse from a residue-field zero to a formal-field zero.
-/
namespace Brent.Paper2.Residual.GradedMatrixSpecialization
open RelativeSpectralCoordinates

variable {A K E : Type*} [CommRing A] [CommRing K] [CommRing E]

/-- Any specialization of the same lift preserves grading established
after an injective scalar extension. -/
theorem graded_of_injective_lift (f : A →+* K) (g : A →+* E)
    (hf : Function.Injective f) (L : Matrix (Fin 8) (Fin 8) A) {e : Nat}
    (h : Graded e (L.map f)) : Graded e (L.map g) := by
  intro i j hij
  have hz : L i j=0 := hf (by
    simpa only [Matrix.map_apply,map_zero] using h i j hij)
  change g (L i j)=0
  rw [hz,map_zero]

end Brent.Paper2.Residual.GradedMatrixSpecialization
