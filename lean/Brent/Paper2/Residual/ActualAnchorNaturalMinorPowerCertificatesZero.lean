import Brent.Paper2.Residual.ActualAnchorNaturalMinorPowerTables

/-! Bounded successor certificates for the original copied tables at reference 0.
Every closed arithmetic goal uses only table entries and the original reference;
the original Gaussian inverse is not evaluated in these certificates. -/
namespace Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor.ReferenceZero

set_option maxRecDepth 16384 in
private theorem power_zero_entries : ∀ i j : I,
    generatorPowerMatrix 0 0 i j = (1 : M) i j := by
  decide +kernel

theorem power_zero : generatorPowerMatrix 0 0 = (1 : M) :=
  Matrix.ext power_zero_entries

private theorem power_step_0 : ∀ i j : I,
    generatorPowerMatrix 0 1 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 0) i j := by
  intro i j
  rw [power_zero, mul_one]

set_option maxRecDepth 16384 in
private theorem power_step_1 : ∀ i j : I,
    generatorPowerMatrix 0 2 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 1) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem power_step_2 : ∀ i j : I,
    generatorPowerMatrix 0 3 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 2) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem power_step_3 : ∀ i j : I,
    generatorPowerMatrix 0 4 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 3) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem power_step_4 : ∀ i j : I,
    generatorPowerMatrix 0 5 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 4) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem power_step_5 : ∀ i j : I,
    generatorPowerMatrix 0 6 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 5) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem power_step_6 : ∀ i j : I,
    generatorPowerMatrix 0 7 i j =
      (generatorPowerMatrix 0 1 * generatorPowerMatrix 0 6) i j := by
  decide +kernel

theorem power_step (k : Fin 7) :
    generatorPowerMatrix 0 k.succ =
      generatorPowerMatrix 0 1 * generatorPowerMatrix 0 k.castSucc := by
  fin_cases k
  · exact Matrix.ext power_step_0
  · exact Matrix.ext power_step_1
  · exact Matrix.ext power_step_2
  · exact Matrix.ext power_step_3
  · exact Matrix.ext power_step_4
  · exact Matrix.ext power_step_5
  · exact Matrix.ext power_step_6

set_option maxRecDepth 16384 in
private theorem basis_zero_entries : ∀ i j : I,
    basisMatrix 0 0 i j = ActualAnchor.ref 0 i j := by
  decide +kernel

theorem basis_zero : basisMatrix 0 0 = ActualAnchor.ref 0 :=
  Matrix.ext basis_zero_entries

set_option maxRecDepth 16384 in
private theorem basis_step_0 : ∀ i j : I,
    basisMatrix 0 1 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 0) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem basis_step_1 : ∀ i j : I,
    basisMatrix 0 2 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 1) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem basis_step_2 : ∀ i j : I,
    basisMatrix 0 3 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 2) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem basis_step_3 : ∀ i j : I,
    basisMatrix 0 4 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 3) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem basis_step_4 : ∀ i j : I,
    basisMatrix 0 5 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 4) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem basis_step_5 : ∀ i j : I,
    basisMatrix 0 6 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 5) i j := by
  decide +kernel

set_option maxRecDepth 16384 in
private theorem basis_step_6 : ∀ i j : I,
    basisMatrix 0 7 i j =
      (generatorPowerMatrix 0 1 * basisMatrix 0 6) i j := by
  decide +kernel

theorem basis_step (k : Fin 7) :
    basisMatrix 0 k.succ =
      generatorPowerMatrix 0 1 * basisMatrix 0 k.castSucc := by
  fin_cases k
  · exact Matrix.ext basis_step_0
  · exact Matrix.ext basis_step_1
  · exact Matrix.ext basis_step_2
  · exact Matrix.ext basis_step_3
  · exact Matrix.ext basis_step_4
  · exact Matrix.ext basis_step_5
  · exact Matrix.ext basis_step_6

end Brent.Paper2.Residual.ActualAnchor.PhysicalMinorCertificate.NaturalMinor.ReferenceZero
