import Brent.Paper2.Spectral.CanonicalTargets
import Mathlib.Data.Matrix.Block

/-! Compact polynomial numerators for the original target-zero generators. -/
namespace Brent.Paper2.Spectral.CanonicalTargets.CompactZero
open Nonlinear.PhysicalSource (H0 H1 Hpoly)
open scoped BigOperators
variable {K : Type*} [Field K] [CharZero K]
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def D (A T s r : K) : K := T^2*(A+1)*(r+s)*(r*s+1)

def K0 (A T s r : K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => match i.val, j.val with
  | 0, 0 => T^2*s*(A + 1)*(r + 1)^2
  | 0, 1 => T^2*r*(A + 1)^2*(r + 1)*(s - 1)
  | 1, 0 => T^2*s*(r + 1)*(s - 1)
  | 1, 1 => T^2*r*(A + 1)*(s - 1)^2
  | 2, 2 => -T*(A*r^2*s + 2*A*r*s + A*s - T^2*r*s^2 + 2*T^2*r*s - T^2*r - T*r^2*s - T*r*s^2 - T*r - T*s)
  | 2, 3 => r*(A + T^2)*(r + 1)*(s - 1)
  | 3, 2 => T^2*s*(A + T^2)*(r + 1)*(s - 1)
  | 3, 3 => T*(-A*r*s^2 + 2*A*r*s - A*r + T^2*r^2*s + 2*T^2*r*s + T^2*s + T*r^2*s + T*r*s^2 + T*r + T*s)
  | _, _ => 0

def K1 (A T s r : K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => match i.val, j.val with
  | 0, 0 => -T^2*r*(A + 1)*(s - 1)*(s + 1)
  | 0, 1 => T^2*r*(A + 1)^2*(r - 1)*(s - 1)
  | 1, 0 => T^2*s*(r + 1)*(s + 1)
  | 1, 1 => -T^2*s*(A + 1)*(r - 1)*(r + 1)
  | 2, 2 => T*(A*T*r^2*s - A*T*r*s^2 + A*T*r - A*T*s - A*r^2*s + A*s - T^2*r*s^2 + T^2*r)
  | 2, 3 => -r*(2*A*T*r*s + 2*A*T - A*r*s - A*r - A*s - A + T^2*r*s - T^2*r - T^2*s + T^2)
  | 3, 2 => -T^2*s*(2*A*T*r*s + 2*A*T - A*r*s + A*r + A*s - A + T^2*r*s + T^2*r + T^2*s + T^2)
  | 3, 3 => -T*(A*T*r^2*s - A*T*r*s^2 + A*T*r - A*T*s + A*r*s^2 - A*r + T^2*r^2*s - T^2*s)
  | _, _ => 0

def K2 (A T s r : K) : Matrix (Fin 4) (Fin 4) K :=
  fun i j => match i.val, j.val with
  | 0, 0 => T^2*s*(A + 1)*(r - 1)*(r + 1)
  | 0, 1 => T^2*r*(A + 1)^2*(r + 1)*(s + 1)
  | 1, 0 => T^2*s*(r - 1)*(s - 1)
  | 1, 1 => T^2*r*(A + 1)*(s - 1)*(s + 1)
  | 2, 2 => T*(A*r^2*s - A*s + T^2*r*s^2 - T^2*r + T*r^2*s - T*r*s^2 + T*r - T*s)
  | 2, 3 => -r*(A*r*s + A*r + A*s + A - T^2*r*s + T^2*r + T^2*s - T^2 + 2*T*r*s + 2*T)
  | 3, 2 => -T^2*s*(A*r*s - A*r - A*s + A - T^2*r*s - T^2*r - T^2*s - T^2 + 2*T*r*s + 2*T)
  | 3, 3 => T*(A*r*s^2 - A*r + T^2*r^2*s - T^2*s - T*r^2*s + T*r*s^2 - T*r + T*s)
  | _, _ => 0


def referenceCoefficients (A T : K) : Fin 4 → K := ![1,1,A+1,T*(A+1)]

def blocks (A T s r : K) (h : Fin 3) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) K :=
  match h.val with
  | 0 => Matrix.fromBlocks (K0 A T s r) 0 0 (-K0 A T (-s) (-r))
  | 1 => Matrix.fromBlocks 0 (K1 A T s r) (-K1 A T (-s) (-r)) 0
  | _ => Matrix.fromBlocks 0 (K2 A T s r) (-K2 A T (-s) (-r)) 0

def numerator (A T s r : K) (h : Fin 3) : M (K := K) :=
  (blocks A T s r h).submatrix
    (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm
    (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8).symm

theorem D_flip (A T s r : K) : D A T (-s) (-r) = -D A T s r := by
  simp only [D]
  ring

theorem eq_of_reindex {a b : M (K := K)}
    (h : a.submatrix (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) =
      b.submatrix (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)) : a = b := by
  ext i j
  let e : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have hij := congrFun (congrFun h (e.symm i)) (e.symm j)
  change a (e (e.symm i)) (e (e.symm j)) = b (e (e.symm i)) (e (e.symm j)) at hij
  simpa only [e.apply_symm_apply] using hij

theorem reindex_numerator (A T s r : K) (h : Fin 3) :
    (numerator A T s r h).submatrix
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8)
        (finSumFinEquiv : Fin 4 ⊕ Fin 4 ≃ Fin 8) = blocks A T s r h := by
  ext i j
  simp only [numerator, Matrix.submatrix_apply, Equiv.symm_apply_apply]

end Brent.Paper2.Spectral.CanonicalTargets.CompactZero
