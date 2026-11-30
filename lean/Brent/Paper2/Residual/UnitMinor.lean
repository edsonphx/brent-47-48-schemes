import Brent.Paper2.Residual.ModularMinor
import Brent.Paper2.Residual.MixedStack
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Common-denominator and local-unit transport of the actual selected
minor. Only integer determinant nonvanishing is transferred from a
finite field; there is no ring homomorphism Rat → ZMod p. -/
namespace Brent.Paper2.Residual.UnitMinor

variable {R : Type*} [CommRing R] {n : Nat}

theorem marked_det_ne_zero (M : Matrix (Fin n) (Fin n) R)
    (mark : R →+* Rat) (d : Rat)
    (Z : Matrix (Fin n) (Fin n) Int)
    (hcleared : Z.map (Int.castRingHom Rat)=d • M.map mark)
    (hz : Z.det≠0) : (M.map mark).det≠0 := by
  intro hzero
  have hz' := ModularMinor.det_rat_ne_zero_of_int Z hz
  apply hz'
  rw [hcleared,Matrix.det_smul,hzero,mul_zero]

theorem unit_of_marked_minor (M : Matrix (Fin n) (Fin n) R)
    (mark : R →+* Rat) (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (d : Rat) (Z : Matrix (Fin n) (Fin n) Int)
    (hcleared : Z.map (Int.castRingHom Rat)=d • M.map mark)
    (hz : Z.det≠0) : IsUnit M.det := by
  apply reflect
  rw [RingHom.map_det,RingHom.mapMatrix_apply]
  exact (marked_det_ne_zero M mark d Z hcleared hz).isUnit

theorem unit_of_modular_minor {p : Nat}
    (M : Matrix (Fin n) (Fin n) R)
    (mark : R →+* Rat) (reflect : ∀ x : R, IsUnit (mark x) → IsUnit x)
    (d : Rat) (Z : Matrix (Fin n) (Fin n) Int)
    (hcleared : Z.map (Int.castRingHom Rat)=d • M.map mark)
    (hz : (Z.map (Int.castRingHom (ZMod p))).det≠0) : IsUnit M.det :=
  unit_of_marked_minor M mark reflect d Z hcleared
    (ModularMinor.det_int_ne_zero_of_modular Z hz)

end Brent.Paper2.Residual.UnitMinor
