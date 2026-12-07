import Brent.Paper2.RestrictedTangents.External.ProjectionKernel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn

/-! Sound packed linear combinations over F_3. The same arithmetic
can check both core-supported relations and the 55 full Jacobian
kernel vectors without materializing dense products. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent.PackedRank
open scoped BigOperators

def sumPacked : List Row → Row
  | [] => zero
  | r :: rs => add 3 r (sumPacked rs)

theorem sumPacked_valid (rs : List Row)
    (h : ∀ r ∈ rs, r.Valid) : (sumPacked rs).Valid := by
  induction rs with
  | nil => exact valid_zero
  | cons r rs ih =>
    exact valid_add 3 (h r (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem sumPacked_value (rs : List Row)
    (h : ∀ r ∈ rs, r.Valid) (k : Nat) :
    value 3 (sumPacked rs) k = (rs.map fun r => value 3 r k).sum := by
  induction rs with
  | nil => simp [sumPacked]
  | cons r rs ih =>
    have ht : ∀ q ∈ rs, q.Valid := fun q hq => h q (by simp [hq])
    simp only [sumPacked,List.map_cons,List.sum_cons]
    rw [value_add (by decide) (h r (by simp)) (sumPacked_valid rs ht),ih ht]

def combination {n : Nat} (B : Fin n → Row) (a : Fin n → Fin 3) : Row :=
  sumPacked (List.ofFn fun i => scale 3 (a i) (B i))

theorem combination_value {n : Nat} (B : Fin n → Row) (a : Fin n → Fin 3)
    (hv : ∀ i, (B i).Valid) (k : Nat) :
    value 3 (combination B a) k =
      ∑ i, (a i).val * value 3 (B i) k := by
  unfold combination
  rw [sumPacked_value]
  · rw [List.map_ofFn,Fin.sum_ofFn]
    apply Finset.sum_congr rfl
    intro i _
    exact value_scale (by decide) (a i) (B i) k
  · rw [List.forall_mem_ofFn_iff]
    exact fun i => valid_scale 3 (a i) (hv i)

theorem value_zero_on_mask (r : Row) (mask k : Nat)
    (h : supportMask r &&& mask = 0) (hk : mask.testBit k = true) :
    value 3 r k = 0 := by
  have hb := congrArg (fun n : Nat => n.testBit k) h
  simp only [Nat.testBit_and,Nat.zero_testBit,hk,Bool.and_true,
    supportMask,Nat.testBit_or,Bool.or_eq_false_iff] at hb
  simp [value,bitVal,hb.1,hb.2]

theorem expansion_zero_of_mask (B : Basis55) (a : Fin 55 → Fin 3)
    (hv : ∀ i, (B i).Valid) (mask : Nat)
    (h : supportMask (combination B a) &&& mask = 0)
    (x : Fin 2304) (hx : mask.testBit x.val = true) :
    expand B (fun i => (a i).val) x = 0 := by
  have h0 := value_zero_on_mask (combination B a) mask x.val h hx
  rw [combination_value B a hv] at h0
  simpa [expand,mul_comm] using h0

end Brent.Paper2.RestrictedTangents.External
