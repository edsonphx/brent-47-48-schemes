import Brent.Paper2.Spectral.BlockDilation
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic

/-! Universal identities used at u=0. These are exact identities, not
tests at selected base points. The graph-specific binding of Ve, Vo and
the receiver slices is left to the concrete coefficient modules. -/
namespace Brent.Paper2.Boundary

variable {R : Type*} [CommRing R]

def adj2 (N : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  !![N 1 1, -N 0 1; -N 1 0, N 0 0]

theorem adj2_sub_one (N : Matrix (Fin 2) (Fin 2) R) :
    adj2 (1-N) = 1-adj2 N := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adj2,Matrix.one_apply] <;> ring

theorem even_zero_section {A : Type*} [Ring A]
    (V J : Aˣ) (D : A)
    (h : D = (↑J⁻¹ : A)*((↑V⁻¹ : A)-1)) :
    (V : A)*(J : A)*D = 1-(V : A) := by
  rw [h]
  calc
    _ = (V : A)*((J : A)*(↑J⁻¹ : A))*((↑V⁻¹ : A)-1) := by noncomm_ring
    _ = 1-(V : A) := by simp [mul_sub]

theorem odd_zero_section (N : Matrix (Fin 2) (Fin 2) R)
    (q : R) (V : Matrix (Fin 2) (Fin 2) R)
    (hV : V = q • adj2 N) :
    q • adj2 (1-N)-(q-1) • V = q • (1-V) := by
  rw [adj2_sub_one,hV]
  ext i j
  simp [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

/-- Undoing the reciprocal graph is regular because the inverse of vY
is represented by v times a unit matrix inverse. -/
theorem reciprocal_inverse_specializes {S : Type*} [CommRing S]
    (f : R →+* S) (v : R) (Linv : Matrix (Fin 4) (Fin 4) R)
    (hv : f v = 0) : (v • Linv).map f = 0 := by
  ext i j
  simp [Matrix.smul_apply,smul_eq_mul,hv]

end Brent.Paper2.Boundary
