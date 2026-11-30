import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A nonzero modular determinant is certified by a left multiplier
and an upper triangular product. No assumption of invertibility of
the multiplier is needed. The actual archived entries must be supplied
and checked, not replaced by a recorded nonzero integer. -/
namespace Brent.Paper2.Residual.ModularMinor
open scoped BigOperators

variable {F : Type*} [Field F] {n : Nat}

theorem det_ne_zero_of_triangular_product
    (M E U : Matrix (Fin n) (Fin n) F)
    (hprod : E*M=U) (htri : U.BlockTriangular id)
    (hdiag : ∀ i, U i i≠0) : M.det≠0 := by
  have hU : U.det≠0 := by
    rw [Matrix.det_of_upperTriangular htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdiag i)
  intro hm
  apply hU
  rw [← hprod,Matrix.det_mul,hm,mul_zero]

theorem det_int_ne_zero_of_modular {p : Nat}
    (M : Matrix (Fin n) (Fin n) Int)
    (h : (M.map (Int.castRingHom (ZMod p))).det≠0) :
    M.det≠0 := by
  intro hm
  apply h
  rw [← Int.cast_det,hm,Int.cast_zero]

theorem det_rat_ne_zero_of_int
    (M : Matrix (Fin n) (Fin n) Int) (h : M.det≠0) :
    (M.map (Int.castRingHom Rat)).det≠0 := by
  rw [← Int.cast_det]
  exact_mod_cast h

end Brent.Paper2.Residual.ModularMinor
