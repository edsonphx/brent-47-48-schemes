import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Untrusted Gaussian inverse generator plus a trusted algebraic
checker. No assumption on the generator is used: its product with
the input is checked entrywise. Works for any prime, unlike the
special packed F2/F3 checker. -/
namespace Brent.Paper2.Residual.InverseReplay

def inverseArray {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) : Array (Array F) :=
  letI : Inhabited F := ⟨0⟩
  Id.run do
    let mut a := (List.ofFn fun i : Fin n =>
      (List.ofFn fun j : Fin (2*n) =>
        if h : j.val<n then M i ⟨j.val,h⟩
        else if i.val=j.val-n then 1 else 0).toArray).toArray
    for k in List.range n do
      let some r := (List.range n).find? (fun i =>
        decide (k ≤ i) && ((a[i]!)[k]! != 0)) | return #[]
      let row := a[r]!
      a := a.set! r a[k]!
      a := a.set! k (row.map fun x => x / row[k]!)
      let pivot := a[k]!
      for i in List.range n do
        if i != k then
          let old := a[i]!
          let c := old[k]!
          if c != 0 then
            a := a.set! i ((List.range (2*n)).map
              (fun j => old[j]! - c*pivot[j]!)).toArray
    return a.map (fun r => r.extract n (2*n))

def inverse {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F :=
  fun i j => ((inverseArray M).getD i.val #[]).getD j.val 0

theorem det_nonzero {F : Type*} [Field F] [DecidableEq F] {n : Nat}
    (M : Matrix (Fin n) (Fin n) F)
    (h : inverse M*M=1) : M.det≠0 := by
  intro hz
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul,hz,mul_zero,Matrix.det_one] at hdet
  exact zero_ne_one hdet

end Brent.Paper2.Residual.InverseReplay
