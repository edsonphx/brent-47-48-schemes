import Brent.RankCertificate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! Two bit planes for exact arithmetic over F2/F3. All arithmetic used by
the rank checker is interpreted by the theorems below; packed words are
not trusted as opaque certificates. This file is a pre-compilation draft. -/
namespace Brent.PackedRank

structure Row where
  one : Nat
  two : Nat
  deriving DecidableEq, Inhabited, Repr

def zero : Row := ⟨0,0⟩

def Row.Valid (a : Row) : Prop := a.one &&& a.two = 0

instance (a : Row) : Decidable a.Valid :=
  inferInstanceAs (Decidable (a.one &&& a.two = 0))

def bitVal (n k : Nat) : Nat := if n.testBit k then 1 else 0

def value (p : Nat) (a : Row) (k : Nat) : ZMod p :=
  (bitVal a.one k : ZMod p) + 2 * (bitVal a.two k : ZMod p)

def valueNat (a : Row) (k : Nat) : Nat := bitVal a.one k + 2 * bitVal a.two k

def supportMask (a : Row) : Nat := a.one ||| a.two

def without (a b : Nat) : Nat := a ^^^ (a &&& b)

def add (p : Nat) (a b : Row) : Row :=
  if p = 2 then ⟨a.one ^^^ b.one,0⟩
  else
    ⟨without a.one (supportMask b) ||| without b.one (supportMask a) |||
        (a.two &&& b.two),
     without a.two (supportMask b) ||| without b.two (supportMask a) |||
        (a.one &&& b.one)⟩

def neg (p : Nat) (a : Row) : Row :=
  if p = 2 then ⟨a.one,0⟩ else ⟨a.two,a.one⟩

def sub (p : Nat) (a b : Row) : Row := add p a (neg p b)

def scale (p : Nat) (c : Fin 3) (a : Row) : Row :=
  if c.val = 0 ∨ (p = 2 ∧ c.val = 2) then zero
  else if c.val = 1 then a else neg p a

@[simp] theorem value_zero (p k : Nat) : value p zero k = 0 := by
  simp [value, zero, bitVal]

@[simp] theorem valid_zero : zero.Valid := by decide

theorem bit_disjoint {a : Row} (ha : a.Valid) (k : Nat) :
    (a.one.testBit k && a.two.testBit k) = false := by
  have h := congrArg (fun x : Nat => x.testBit k) ha
  simpa [Row.Valid] using h

theorem valid_add (p : Nat) {a b : Row} (ha : a.Valid) (hb : b.Valid) :
    (add p a b).Valid := by
  unfold Row.Valid
  apply Nat.eq_of_testBit_eq
  intro k
  have h1 := bit_disjoint ha k
  have h2 := bit_disjoint hb k
  by_cases hp : p = 2
  · simp [add,hp]
  · simp only [add, if_neg hp, supportMask, without, Nat.testBit_and,
      Nat.testBit_or, Nat.testBit_xor, Nat.zero_testBit]
    cases hA : a.one.testBit k <;> cases hB : a.two.testBit k <;>
      cases hC : b.one.testBit k <;> cases hD : b.two.testBit k <;>
      simp_all

theorem valid_neg (p : Nat) {a : Row} (ha : a.Valid) : (neg p a).Valid := by
  unfold Row.Valid
  by_cases h : p = 2
  · simp [neg,h]
  · simpa [neg,h,Nat.and_comm] using ha

theorem value_add {p : Nat} (hp : p = 2 ∨ p = 3) {a b : Row}
    (ha : a.Valid) (hb : b.Valid) (k : Nat) :
    value p (add p a b) k = value p a k + value p b k := by
  have h1 := bit_disjoint ha k
  have h2 := bit_disjoint hb k
  rcases hp with rfl | rfl
  · simp only [add, if_pos rfl, value, bitVal, Nat.testBit_xor, Nat.zero_testBit]
    cases hA : a.one.testBit k <;> cases hB : a.two.testBit k <;>
      cases hC : b.one.testBit k <;> cases hD : b.two.testBit k <;>
      simp_all <;> decide
  · simp only [add, if_neg (by decide : (3 : Nat) ≠ 2), value, bitVal, supportMask,
      without, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    cases hA : a.one.testBit k <;> cases hB : a.two.testBit k <;>
      cases hC : b.one.testBit k <;> cases hD : b.two.testBit k <;>
      simp_all <;> decide

theorem value_neg {p : Nat} (hp : p = 2 ∨ p = 3) (a : Row) (k : Nat) :
    value p (neg p a) k = -value p a k := by
  rcases hp with rfl | rfl <;>
    cases hA : a.one.testBit k <;> cases hB : a.two.testBit k <;>
    simp [neg,value,bitVal,hA,hB] <;> decide

theorem valid_sub (p : Nat) {a b : Row} (ha : a.Valid) (hb : b.Valid) :
    (sub p a b).Valid := valid_add p ha (valid_neg p hb)

theorem value_sub {p : Nat} (hp : p = 2 ∨ p = 3) {a b : Row}
    (ha : a.Valid) (hb : b.Valid) (k : Nat) :
    value p (sub p a b) k = value p a k - value p b k := by
  rw [sub,value_add hp ha (valid_neg p hb),value_neg hp,sub_eq_add_neg]

theorem valid_scale (p : Nat) (c : Fin 3) {a : Row} (ha : a.Valid) :
    (scale p c a).Valid := by
  unfold scale
  split_ifs
  · exact valid_zero
  · exact ha
  · exact valid_neg p ha

theorem value_scale {p : Nat} (hp : p = 2 ∨ p = 3) (c : Fin 3)
    (a : Row) (k : Nat) :
    value p (scale p c a) k = (c.val : ZMod p) * value p a k := by
  have htwo2 : (2 : ZMod 2) = 0 := by decide
  have htwo3 : (2 : ZMod 3) = -1 := by decide
  rcases hp with rfl | rfl <;> fin_cases c <;>
    simp [scale,value_neg (by decide : (2 : Nat) = 2 ∨ 2 = 3),
      value_neg (by decide : (3 : Nat) = 2 ∨ 3 = 3),htwo2,htwo3]

def singleton (p k : Nat) (v : Int) : Row :=
  let c := v % (p : Int)
  if c = 1 then ⟨2^k,0⟩ else if c = 2 then ⟨0,2^k⟩ else zero

theorem singleton_valid (p k : Nat) (v : Int) : (singleton p k v).Valid := by
  unfold singleton Row.Valid
  dsimp
  split_ifs <;> simp [zero]

private theorem int_mod_cast (p : Nat) (v : Int) :
    ((v % (p : Int) : Int) : ZMod p) = (v : ZMod p) := by
  have h := congrArg (fun a : Int => (a : ZMod p)) (Int.emod_add_ediv v (p : Int))
  push_cast at h
  simpa using h

theorem value_singleton {p : Nat} (hp : p = 2 ∨ p = 3) (j k : Nat) (v : Int) :
    value p (singleton p j v) k = if j = k then (v : ZMod p) else 0 := by
  have hc := int_mod_cast p v
  have hp0 : (0 : Int) < p := by rcases hp with rfl | rfl <;> decide
  have h0 := Int.emod_nonneg v (ne_of_gt hp0)
  have hlt := Int.emod_lt_of_pos v hp0
  have cases' : v % (p : Int) = 0 ∨ v % (p : Int) = 1 ∨ v % (p : Int) = 2 := by
    rcases hp with rfl | rfl <;> omega
  rcases cases' with h | h | h <;>
    by_cases hj : j = k <;>
    simp [singleton,h,value,bitVal,zero,Nat.testBit_two_pow,hj] at hc ⊢ <;>
    simp_all

/-- Packing sums duplicate entries rather than assuming a canonical sparse row. -/
def pack (p : Nat) : SparseRow.Row → Row
  | [] => zero
  | (j,v) :: xs => add p (singleton p j v) (pack p xs)

theorem valid_pack (p : Nat) (xs : SparseRow.Row) : (pack p xs).Valid := by
  induction xs with
  | nil => exact valid_zero
  | cons x xs ih =>
    rcases x with ⟨j,v⟩
    exact valid_add p (singleton_valid p j v) ih

theorem value_pack {p : Nat} (hp : p = 2 ∨ p = 3) (xs : SparseRow.Row) (k : Nat) :
    value p (pack p xs) k = (SparseRow.coefficient k xs : ZMod p) := by
  induction xs with
  | nil => simp [pack,SparseRow.coefficient]
  | cons x xs ih =>
    rcases x with ⟨j,v⟩
    simp only [pack,SparseRow.coefficient]
    rw [value_add hp (singleton_valid p j v) (valid_pack p xs),value_singleton hp,ih]
    by_cases h : j = k <;> simp [h]

theorem value_zero_above (p : Nat) (a : Row) (j k : Nat)
    (h : supportMask a >>> (j+1) = 0) (hk : j < k) :
    value p a k = 0 := by
  have hh := congrArg (fun n : Nat => n.testBit (k-(j+1))) h
  dsimp only at hh
  rw [Nat.testBit_shiftRight, Nat.add_sub_of_le (by omega : j+1 ≤ k),
    Nat.zero_testBit] at hh
  simp only [supportMask,Nat.testBit_or,Bool.or_eq_false_iff] at hh
  simp [value,bitVal,hh.1,hh.2]

end Brent.PackedRank
