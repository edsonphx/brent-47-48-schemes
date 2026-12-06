import Brent.Paper2.Residual.ActualAnchorInputData
import Brent.Paper2.Residual.GaussianInverseProgram
import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Ext
import Mathlib.Tactic.NormNum.Prime

/-! The original cached matrix operations and infinitesimal receiver at the
physical anchor. Their group reconstruction certificates remain in
ActualAnchorGroups. -/
namespace Brent.Paper2.Residual.ActualAnchor
open scoped BigOperators
local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩

def cache {m n : Nat} (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F :=
  let a := Array.ofFn fun i : Fin m => Array.ofFn fun j : Fin n => A i j
  fun i j => (a.getD i.val #[]).getD j.val 0
theorem cache_eq {m n : Nat} (A : Matrix (Fin m) (Fin n) F) :
    cache A = A := by
  ext i j
  simp [cache,Array.getD,Fin.isLt]
def inverse {n : Nat} (A : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) F :=
  let a := Residual.InverseReplay.inverseArray (cache A)
  fun i j => (a.getD i.val #[]).getD j.val 0
theorem inverse_eq {n : Nat} (A : Matrix (Fin n) (Fin n) F) :
    inverse A=Residual.InverseReplay.inverse A := by
  change Residual.InverseReplay.inverse (cache A) = Residual.InverseReplay.inverse A
  rw [cache_eq]

def normalReceiver (k : I) : M :=
  if h : k.val<4 then velocity 0 ⟨k.val,h⟩ else 0

end Brent.Paper2.Residual.ActualAnchor
