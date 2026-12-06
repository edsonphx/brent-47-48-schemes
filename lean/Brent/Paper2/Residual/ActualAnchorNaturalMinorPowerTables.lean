import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries
import Brent.Paper2.Residual.ActualCyclicReference
import Brent.Paper2.Residual.GaussianInverseCorrectness
import Mathlib.Tactic.NormNum.Prime

/-! Field interpretations of the existing natural power and basis tables.
The original inverse and generator are bound symbolically to the independent
reference witnesses before either finite generator seed is checked. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor

private local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def generatorPowerMatrix (g : Fin 2) (n : Fin 8) : M :=
  Matrix.of fun i j => (generatorPowerEntry g n i j : F)

def basisMatrix (g : Fin 2) (n : Fin 8) : M :=
  Matrix.of fun i j => (basisEntry g n i j : F)

theorem reference_inverse_binding (g : Fin 2) :
    ActualAnchor.inverse (ActualAnchor.ref g) = ActualCyclicReference.leftInverse g := by
  rw [ActualAnchor.inverse_eq]
  exact Matrix.left_inv_eq_left_inv
    (Brent.Paper2.Residual.GaussianEliminationStages.inverse_mul_of_left_inverse
      (ActualAnchor.ref g) (ActualCyclicReference.leftInverse g)
      (ActualCyclicReference.left_inverse g))
    (ActualCyclicReference.left_inverse g)

set_option maxRecDepth 16384 in
private theorem generator_seed_zero : ∀ i j : I,
    generatorPowerMatrix 0 1 i j =
      (T 0 6 * ActualCyclicReference.leftInverse 0) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem generator_seed_one : ∀ i j : I,
    generatorPowerMatrix 1 1 i j =
      (T 1 6 * ActualCyclicReference.leftInverse 1) i j := by
  decide +kernel

theorem generator_matrix_eq (g : Fin 2) :
    generatorPowerMatrix g 1 = ActualAnchor.gen g := by
  have hseed : generatorPowerMatrix g 1 =
      T g 6 * ActualCyclicReference.leftInverse g := by
    fin_cases g
    · exact Matrix.ext generator_seed_zero
    · exact Matrix.ext generator_seed_one
  calc
    generatorPowerMatrix g 1 =
        T g 6 * ActualCyclicReference.leftInverse g := hseed
    _ = T g 6 * ActualAnchor.inverse (ActualAnchor.ref g) := by
      rw [reference_inverse_binding]
    _ = ActualAnchor.gen g :=
      (ActualAnchor.cache_eq (T g 6 * ActualAnchor.inverse (ActualAnchor.ref g))).symm

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor
