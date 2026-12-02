import Brent.Paper2.PackedField
import Brent.Paper2.Jacobian
import Mathlib.Algebra.Field.ZMod

/-! A reflected Gaussian-elimination certificate. Generation may be replaced
by a fast external generator; the correctness statement checks earlier row
indices, complete row identities, triangular pivots and coverage.
The construction does not use any unproved oracle for rank. -/
namespace Brent.PackedRank
open scoped BigOperators

def replay {n : Nat} (p : Nat) (prior : Fin n → Row) (r : Row) :
    List (Fin n × Fin 3) → Row
  | [] => r
  | (i,c) :: xs => replay p prior (sub p r (scale p c (prior i))) xs

theorem replay_valid {n : Nat} (p : Nat) (prior : Fin n → Row)
    (hv : ∀ i, (prior i).Valid) (r : Row) (hr : r.Valid)
    (xs : List (Fin n × Fin 3)) : (replay p prior r xs).Valid := by
  induction xs generalizing r with
  | nil => exact hr
  | cons x xs ih =>
    rcases x with ⟨i,c⟩
    exact ih _ (valid_sub p hr (valid_scale p c (hv i)))

theorem replay_value {n p : Nat} (hp : p = 2 ∨ p = 3) (prior : Fin n → Row)
    (hv : ∀ i, (prior i).Valid) (r : Row) (hr : r.Valid)
    (xs : List (Fin n × Fin 3)) (k : Nat) :
    value p (replay p prior r xs) k =
      value p r k - (xs.map fun x => (x.2.val : ZMod p) * value p (prior x.1) k).sum := by
  induction xs generalizing r with
  | nil => simp [replay]
  | cons x xs ih =>
    rcases x with ⟨i,c⟩
    simp only [replay,List.map_cons,List.sum_cons]
    rw [ih _ (valid_sub p hr (valid_scale p c (hv i))),
      value_sub hp hr (valid_scale p c (hv i)),value_scale hp]
    ring

structure Trace (n width rank : Nat) where
  reduced : Fin n → Row
  operations : Fin n → List (Fin n × Fin 3)
  select : Fin rank → Fin n
  pivot : Fin rank → Fin width
  cover : Fin n → Option (Fin rank)

def checkStep {n w r : Nat} (p : Nat) (original : Fin n → SparseRow.Row)
    (t : Trace n w r) (i : Fin n) : Bool :=
  (decide (t.reduced i).Valid &&
  (t.operations i).all (fun a => decide (a.1 < i))) &&
  decide (replay p t.reduced (pack p (original i)) (t.operations i) = t.reduced i)

def checkPivot {n w r : Nat} (p : Nat) (t : Trace n w r) (i : Fin r) : Bool :=
  decide (value p (t.reduced (t.select i)) (t.pivot i).val ≠ 0) &&
  decide (supportMask (t.reduced (t.select i)) >>> ((t.pivot i).val+1) = 0)

def checkCover {n w r : Nat} (t : Trace n w r) (i : Fin n) : Bool :=
  match t.cover i with
  | none => decide (t.reduced i = zero)
  | some j => decide (t.select j = i)

theorem rank_of_checks {n w r p : Nat} [Fact p.Prime] {κ : Type*}
    (hp : p = 2 ∨ p = 3) (coord : κ ≃ Fin w)
    (original : Fin n → SparseRow.Row) (t : Trace n w r)
    (hstep : ∀ i, checkStep p original t i = true)
    (hpiv : ∀ i, checkPivot p t i = true)
    (hcover : ∀ i, checkCover t i = true)
    (horder : ∀ i j : Fin r, i < j → t.pivot j < t.pivot i) :
    Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range
      (fun i => SparseRow.decode (K := ZMod p) (fun k => (coord k).val) (original i)))) = r := by
  have hs (i : Fin n) := hstep i
  simp only [checkStep,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs
  have hv : ∀ i, (t.reduced i).Valid := fun i => (hs i).1.1
  let d (i : Fin n) (k : κ) := value p (t.reduced i) (coord k).val
  apply rowRank_eq_of_elimination (reduced := d)
    (steps := fun i => (t.operations i).map fun (j,a) => (j,(a.val : ZMod p)))
    (select := t.select) (pivot := fun i => coord.symm (t.pivot i))
  · intro i a ha
    obtain ⟨⟨j,c⟩,hj,rfl⟩ := List.mem_map.mp ha
    exact (hs i).1.2 _ hj
  · intro i
    funext k
    have h := replay_value hp t.reduced hv (pack p (original i))
      (valid_pack p (original i)) (t.operations i) (coord k).val
    rw [(hs i).2, value_pack hp] at h
    simpa [d,SparseRow.decode,Pi.list_sum_apply,List.map_map,Function.comp_def,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul] using h
  · intro i
    have h := hpiv i
    simp only [checkPivot,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [d] using h.1
  · intro i j hj
    have h := hpiv i
    simp only [checkPivot,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [d] using value_zero_above p _ _ _ h.2 (horder j i hj)
  · intro i
    have h := hcover i
    cases hc : t.cover i with
    | none =>
      left
      simp [checkCover,hc] at h
      funext k
      simp [d,h]
    | some j =>
      right
      exact ⟨j,by simpa [checkCover,hc] using h⟩

/-- Compact state of the untrusted (but executable) witness generator. -/
structure RawTrace where
  rows : Array Row
  ops : Array (List (Nat × Fin 3))
  owners : Array (Option Nat)
  deriving Inhabited

def buildRaw {n : Nat} [NeZero n] (p width : Nat) (source : Fin n → SparseRow.Row) :
    RawTrace := Id.run do
  let mut rows : Array Row := #[]
  let mut ops : Array (List (Nat × Fin 3)) := #[]
  let mut owners : Array (Option Nat) := Array.replicate width none
  for i in List.range n do
    let mut v := pack p (source (Fin.ofNat n i))
    let mut steps : List (Nat × Fin 3) := []
    for _ in List.range (width+1) do
      if supportMask v = 0 then break
      let j := (supportMask v).log2
      match owners.getD j none with
      | none =>
        owners := owners.set! j (some i)
        break
      | some a =>
        let w := rows.getD a zero
        -- Every nonzero element of F2 or F3 is its own inverse.
        let c : Fin 3 := Fin.ofNat 3 ((valueNat v j * valueNat w j) % p)
        v := sub p v (scale p c w)
        steps := (a,c) :: steps
    rows := rows.push v
    ops := ops.push steps.reverse
  return ⟨rows,ops,owners⟩

/-- Sort pivots by decreasing bit number, and construct an explicit coverage map.
Missing entries have defaults; the checks, not this constructor, enforce correctness. -/
def traceOfRaw {n w r : Nat} [NeZero n] [NeZero w] [NeZero r]
    (raw : RawTrace) : Trace n w r := Id.run do
  let pairs : Array (Nat × Nat) :=
    ((List.range w).reverse.filterMap fun j =>
      (raw.owners.getD j none).map fun i => (i,j)).toArray
  let mut cover : Array (Option (Fin r)) := Array.replicate n none
  for j in List.range r do
    cover := cover.set! (pairs.getD j (0,0)).1 (some (Fin.ofNat r j))
  return {
    reduced := fun i => raw.rows.getD i.val zero
    operations := fun i => (raw.ops.getD i.val []).map fun (j,c) => (Fin.ofNat n j,c)
    select := fun i => Fin.ofNat n (pairs.getD i.val (0,0)).1
    pivot := fun i => Fin.ofNat w (pairs.getD i.val (0,0)).2
    cover := fun i => cover.getD i.val none }

def build {n w r : Nat} [NeZero n] [NeZero w] [NeZero r]
    (p : Nat) (source : Fin n → SparseRow.Row) : Trace n w r :=
  traceOfRaw (buildRaw p w source)

/-- Adjacent comparison is enough to certify decreasing pivot order. -/
def checkOrder {n w r : Nat} (t : Trace n w (r+1)) (i : Fin r) : Bool :=
  decide (t.pivot i.succ < t.pivot i.castSucc)

theorem order_of_checks {n w r : Nat} (t : Trace n w (r+1))
    (h : ∀ i, checkOrder t i = true) :
    ∀ i j : Fin (r+1), i < j → t.pivot j < t.pivot i := by
  have hm : StrictMono (fun i : Fin (r+1) => (OrderDual.toDual (t.pivot i))) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact of_decide_eq_true (h i)
  exact fun i j hij => hm hij

end Brent.PackedRank
