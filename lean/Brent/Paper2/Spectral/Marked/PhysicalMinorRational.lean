import Brent.Paper2.Spectral.Marked.PhysicalMinor
import Brent.Paper2.Residual.ModularMinor

/-! Characteristic-zero certificate for the independently reconstructed
marked physical chart. The integer clearing step is checked explicitly.
There is no reduction homomorphism from Rat to a finite field. -/
namespace Brent.Paper2.Spectral.MarkedPhysical

def commonDen : Nat := 7560 * 4^8
def minorZ : Matrix (Fin 172) (Fin 172) Int :=
  fun i j => ((commonDen : Rat)*minorQ i j).num

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem clear_entries : ∀ i j : Fin 172,
    (minorZ i j : Rat)=(commonDen : Rat)*minorQ i j := by decide +kernel

theorem clear_matrix :
    minorZ.map (Int.castRingHom Rat)=(commonDen : Rat) • minorQ := by
  ext i j
  exact clear_entries i j

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem modular_entries : ∀ i j : Fin 172,
    (minorZ i j : ZMod 3943)=(commonDen : ZMod 3943)*minorF i j := by decide +kernel

theorem modular_matrix :
    minorZ.map (Int.castRingHom (ZMod 3943))=(commonDen : ZMod 3943) • minorF := by
  ext i j
  exact modular_entries i j

theorem rational_minor_nonzero : minorQ.det≠0 := by
  have hz : (minorZ.map (Int.castRingHom (ZMod 3943))).det≠0 := by
    rw [modular_matrix,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) minor_nonzero_mod3943
  have hi := Residual.ModularMinor.det_int_ne_zero_of_modular minorZ hz
  have hq := Residual.ModularMinor.det_rat_ne_zero_of_int minorZ hi
  rw [clear_matrix,Matrix.det_smul] at hq
  intro h
  exact hq (by rw [h,mul_zero])

end Brent.Paper2.Spectral.MarkedPhysical
