import Brent.Formal.DualPowerProduct
import Brent.Paper2.Residual.RationalPhysicalJacobianData
import Mathlib.Data.Matrix.DualNumber

/-! The original rational power-basis derivative is the exact dual-number
derivative through power eight. Its finite basis lookup is used only at
indices strictly below eight; no periodic power identity is assumed. -/
namespace Brent.Paper2.Residual.RationalAnchor

open Nonlinear.Receiving (cache_eq)

/-- The original receiving aggregate has a zero slice at index zero. -/
theorem initial_slice_zero : T 0 0=0 := by
  simp [T,Nonlinear.Receiving.anchorAggregate,Nonlinear.Receiving.sliceChange,
    Nonlinear.Receiving.aggregate,cache_eq]

/-- The four fitted coefficients of that exact zero slice vanish independently
of the reference inverse and the power-basis pivot inverse. -/
theorem initial_coefficients_zero (l : Fin 4) : coefficients 0 0 l=0 := by
  simp [coefficients,initial_slice_zero,packed]

theorem basisDerivative_zero (g : Fin 2) (n : Nat) :
    basisDerivative g 0 0 n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [basisDerivative,ih,zero_mul,mul_zero,zero_add,cache_eq]

theorem basisDerivative_dual (g : Fin 2) (dR dG : M)
    (n : Nat) (hn : n≤8) :
    ((⟨gen g,dG⟩ : DualNumber M)^n*⟨ref g,dR⟩).snd=
      basisDerivative g dR dG n := by
  refine Brent.Formal.DualPowerProduct.snd_power_mul_of_recurrence
    (⟨gen g,dG⟩ : DualNumber M) ⟨ref g,dR⟩
    (basisDerivative g dR dG) 8 rfl ?_ n hn
  intro k hk
  change dG*(gen g^k*ref g)+gen g*basisDerivative g dR dG k=
    basisDerivative g dR dG (k+1)
  simp only [basisDerivative,basis,cache_eq,Fin.ofNat,Nat.mod_eq_of_lt hk]

end Brent.Paper2.Residual.RationalAnchor
