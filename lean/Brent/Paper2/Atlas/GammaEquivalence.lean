import Brent.Paper2.Data
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! The explicit Gamma47-B -> C5 certificate from verification/gamma-equivalence.json.
All matrices are in cyclic coordinates, so mode 2 is the transpose
of the direct output factor. Each check is at most one summand. -/
namespace Brent.Paper2.Atlas
abbrev M2 := Matrix Vertex Vertex (ZMod 2)

def cyclicFactor (p : BinaryPoint) (s : Term47) (m : Fin 3) : M2 :=
  fun i j => if m = 0 then (binary p).u s (i,j)
    else if m = 1 then (binary p).v s (i,j) else (binary p).w s (j,i)

def gammaG (m : Fin 3) : M2 :=
  if m = 0 then !![1, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  else if m = 1 then !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
  else !![1, 1, 1, 0; 0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1]

def gammaGi (m : Fin 3) : M2 :=
  if m = 0 then !![1, 1, 1, 1; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
  else if m = 1 then !![1, 0, 0, 0; 1, 1, 0, 0; 1, 0, 1, 0; 1, 0, 0, 1]
  else !![1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0; 0, 1, 1, 1]

theorem gamma_right (m : Fin 3) : gammaG m * gammaGi m = 1 := by
  fin_cases m <;> decide +kernel

theorem gamma_left (m : Fin 3) : gammaGi m * gammaG m = 1 := by
  fin_cases m <;> decide +kernel

def gammaPerm : Term47 → Term47 :=
  fun s => (#[30, 18, 39, 11, 10, 31, 1, 37, 26, 36, 19, 24, 21, 16, 23, 17, 25, 20, 22, 8, 38, 33, 5, 41, 15, 4, 35, 42, 27, 34, 0, 45, 43, 12, 44, 28, 46, 7, 3, 2, 13, 29, 14, 6, 40, 32, 9] : Array Term47).getD s.val 0

theorem gamma_perm_injective : Function.Injective gammaPerm := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem gamma_cross (s : Term47) (m : Fin 3) :
    gammaG m * cyclicFactor .gamma47B s (m+2) =
      cyclicFactor .c5 (gammaPerm s) m * gammaG (m+1) := by
  fin_cases s <;> fin_cases m <;> decide +kernel

/-- The actual action formula, with the prescribed rotation by two,
not an equivalence inferred from matching rank fingerprints. -/
theorem gamma_equivalent_c5 :
    ∃ (G : Fin 3 → M2ˣ) (σ : Equiv.Perm Term47),
      ∀ s m, cyclicFactor .c5 (σ s) m =
        (G m : M2) * cyclicFactor .gamma47B s (m+2) * ↑(G (m+1))⁻¹ := by
  let G : Fin 3 → M2ˣ := fun m => ⟨gammaG m,gammaGi m,gamma_right m,gamma_left m⟩
  let σ : Equiv.Perm Term47 :=
    Equiv.ofBijective gammaPerm ⟨gamma_perm_injective,
      Finite.injective_iff_surjective.mp gamma_perm_injective⟩
  refine ⟨G,σ,?_⟩
  intro s m
  change cyclicFactor .c5 (gammaPerm s) m =
    gammaG m * cyclicFactor .gamma47B s (m+2) * gammaGi (m+1)
  rw [gamma_cross, Matrix.mul_assoc, gamma_right, Matrix.mul_one]

end Brent.Paper2.Atlas
