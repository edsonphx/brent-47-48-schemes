import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Packed exact array representations for the staged replay of the
original forty-six-row spectral inverses. The physical matrix bindings
are checked separately, so the transition checks need only the finite field. -/
namespace Brent.Paper2.Residual.ActualAnchorSpectralElimination
set_option Elab.async false

def rowsOfPacked (rows : Array Nat) : Array (Array (ZMod 3943)) :=
  (List.ofFn fun i : Fin 46 =>
    (List.ofFn fun j : Fin 92 =>
      (((rows.getD i.val 0 >>> (12*j.val)) % 4096 : Nat) : ZMod 3943)).toArray).toArray

end Brent.Paper2.Residual.ActualAnchorSpectralElimination
