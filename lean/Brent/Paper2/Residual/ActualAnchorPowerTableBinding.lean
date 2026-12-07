import Brent.Paper2.Residual.ActualAnchorCyclicData
import Brent.Paper2.Residual.ActualAnchorNaturalMinorEntries
import Mathlib.Data.Matrix.Mul

/-! Bind the existing natural scalar tables to the original modular power
matrices by their initial values and seven finite recurrence steps.
The original archive, reference inverse and generator remain unchanged. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTables
open PhysicalMinorCertificate

def basisTable (g : Fin 2) (n : I) : M :=
  fun a b => (NaturalMinor.basisEntry g n a b : F)

def generatorTable (g : Fin 2) (n : I) : M :=
  fun a b => (NaturalMinor.generatorPowerEntry g n a b : F)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_zero : ∀ g : Fin 2, basisTable g 0=ref g := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem generator_zero : ∀ g : Fin 2, generatorTable g 0=(1 : M) := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem generator_one : ∀ g : Fin 2, generatorTable g 1=gen g := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem basis_step : ∀ (g : Fin 2) (n : Fin 7),
    basisTable g n.succ=generatorTable g 1*basisTable g n.castSucc := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem generator_step : ∀ (g : Fin 2) (n : Fin 7),
    generatorTable g n.succ=generatorTable g 1*generatorTable g n.castSucc := by
  decide +kernel

/-- Finite induction binds the entire existing generator-power table. -/
theorem generator_binding (g : Fin 2) (n : I) :
    generatorTable g n=(gen g)^n.val := by
  induction n using Fin.induction with
  | zero => simpa only [pow_zero] using generator_zero g
  | succ n ih =>
      rw [generator_step, ih, generator_one]
      exact (pow_succ' (gen g) n.val).symm

/-- The same recurrence starts from the unchanged reference slice. -/
theorem basis_binding (g : Fin 2) (n : I) :
    basisTable g n=powerBasis g n := by
  have h : basisTable g n=(gen g)^n.val*ref g := by
    induction n using Fin.induction with
    | zero => simpa only [Fin.val_zero,pow_zero,one_mul] using basis_zero g
    | succ n ih =>
        rw [basis_step, ih, generator_one]
        change gen g*((gen g)^n.val*ref g)=(gen g)^(n.val+1)*ref g
        rw [pow_succ',mul_assoc]
  simpa only [powerBasis,cache_eq] using h

theorem basis_entry (g : Fin 2) (n a b : I) :
    (NaturalMinor.basisEntry g n a b : F)=powerBasis g n a b :=
  congrArg (fun A : M => A a b) (basis_binding g n)

theorem generator_entry (g : Fin 2) (n a b : I) :
    (NaturalMinor.generatorPowerEntry g n a b : F)=((gen g)^n.val) a b :=
  congrArg (fun A : M => A a b) (generator_binding g n)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem coefficient_cast : ∀ (g : Fin 2) (k : I) (l : Fin 4),
    (NaturalMinor.coefficient g k l : F)=coefficient g k l := by
  decide +kernel

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorTables
