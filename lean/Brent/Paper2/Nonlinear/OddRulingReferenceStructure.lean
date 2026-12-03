import Brent.Paper2.Nonlinear.OddRulingData
import Brent.Paper2.Residual.GaussianInverseProgram
import Mathlib.Data.Matrix.Mul

/-! The original odd rank-witness reference construction, isolated from
its large coefficient operator and characteristic-polynomial formulas.
Every declaration below is moved verbatim from OddRulingOperator.
-/
namespace Brent.Paper2.Nonlinear.OddRuling
open scoped BigOperators
local instance : Fact (Nat.Prime 1013) := ⟨by norm_num⟩

def cache {n : Nat} (a : M n) : M n :=
  let v := Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => a i j
  fun i j => (v.getD i.val #[]).getD j.val 0
def inv {n : Nat} (a : M n) : M n :=
  let v := Residual.InverseReplay.inverseArray a
  fun i j => (v.getD i.val #[]).getD j.val 0
def block (a : M 8) (g : Nat) : M 4 :=
  fun i j => a (Fin.ofNat 8 (4*g+i.val)) (Fin.ofNat 8 (4*g+j.val))
def kron (a b : M 4) : M 16 := fun i j =>
  a (Fin.ofNat 4 (i.val/4)) (Fin.ofNat 4 (j.val/4))*
  b (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
def comm (a : M 4) : M 16 := kron a 1-kron 1 a.transpose

structure Ref where
  r : M 8
  u : M 8
  j0 : M 8
  j1 : M 8
  s : F
  b : F
def ref (x : F) : Ref :=
  let r := cache (R 0+x • R 1)
  let u := cache (inv (cache (r.transpose*Om))*Z)
  let j0 := inv r
  let a := cache (u*j0)
  let s := (∑ i : Fin 4, a (Fin.ofNat 8 i.val) (Fin.ofNat 8 i.val))/2
  let b := (s • a-a*a) 0 0
  let j1 := cache (j0*(s • (1 : M 8)-a))
  ⟨r,u,j0,j1,s,b⟩
def leftRef := ref ell
def rightRef := ref mu
def el : F := (mu*mix 0 0-mix 2 0)/(mu-ell)
def em : F := (mix 2 0-ell*mix 0 0)/(mu-ell)
end Brent.Paper2.Nonlinear.OddRuling
