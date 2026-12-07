import Brent.Paper2.Nonlinear.DonorPackedDag

/-! Canonical ordering of commutative physical subcircuits before
flat interning. Fingerprints only choose an operand order. Ties use an exact syntax
ordering; actual graph hits still require exact node equality.
Simple identity elimination is justified over every commutative ring.
All arithmetic is executable Lean. -/
namespace Brent.Paper2.Nonlinear.DonorPackedCanonical
open Brent.Paper2.Archive
open DonorPackedTree (Tree evaluate zero one)
set_option Elab.async false

abbrev Tagged := Nat × Tree

private def mix (tag a b : Nat) : Nat :=
  (65599 * (65599 * tag + a) + b) % 4294967291

def leaf (p : DonorSparseInteger.Sparse) : Tagged :=
  (DonorPackedDag.fingerprint (.leaf p),.leaf p)

def z : Tagged := leaf []

def nodeAdd (a b : Tagged) : Tagged :=
  (mix 11 a.1 b.1,.add a.2 b.2)

def nodeSub (a b : Tagged) : Tagged :=
  (mix 13 a.1 b.1,.sub a.2 b.2)

def nodeMul (a b : Tagged) : Tagged :=
  (mix 17 a.1 b.1,.mul a.2 b.2)

/-- Prefix-coded syntax is used only on fingerprint ties. The leaf
length and all six exponents, key and signed coefficient are retained.
Even a defective ordering could affect only sharing, never soundness. -/
private def signedCode (n : ℤ) : Nat :=
  2*n.natAbs + if n < 0 then 1 else 0

private def termCode (t : DonorSparseInteger.Term) : List Nat :=
  [t.exponent.a,t.exponent.b,t.exponent.c,t.exponent.d,t.exponent.e,
    t.exponent.f,t.key,signedCode t.coeff]

def code : Tree → List Nat
  | .leaf p => 0 :: p.length :: p.flatMap termCode
  | .add a b => 1 :: (code a ++ code b)
  | .sub a b => 2 :: (code a ++ code b)
  | .mul a b => 3 :: (code a ++ code b)

private def lexLE : List Nat → List Nat → Bool
  | [],_ => true
  | _::_,[] => false
  | a::as,b::bs => if a=b then lexLE as bs else decide (a<b)

def ordered (a b : Tagged) : Bool :=
  if a.1=b.1 then lexLE (code a.2) (code b.2) else decide (a.1<b.1)

def add (a b : Tagged) : Tagged :=
  if a.2 = zero then b
  else if b.2 = zero then a
  else if ordered a b then nodeAdd a b else nodeAdd b a

def sub (a b : Tagged) : Tagged :=
  if b.2 = zero then a
  else if a.1 = b.1 ∧ a.2 = b.2 then z
  else nodeSub a b

def mul (a b : Tagged) : Tagged :=
  if a.2 = zero ∨ b.2 = zero then z
  else if a.2 = one then b
  else if b.2 = one then a
  else if ordered a b then nodeMul a b else nodeMul b a

def normalize : Tree → Tagged
  | .leaf p => leaf p
  | .add a b => add (normalize a) (normalize b)
  | .sub a b => sub (normalize a) (normalize b)
  | .mul a b => mul (normalize a) (normalize b)

section Sound
variable {R : Type*} [CommRing R]

private theorem eval_zero (x : Fin 6 → R) : evaluate x zero = 0 := rfl

private theorem eval_one (x : Fin 6 → R) : evaluate x one = 1 := by
  simpa [one,evaluate] using DonorSparseInteger.denote_natural x 1

theorem add_sound (x : Fin 6 → R) (a b : Tagged) :
    evaluate x (add a b).2 = evaluate x a.2 + evaluate x b.2 := by
  unfold add
  split
  · rename_i h
    simp [h,eval_zero]
  · split
    · rename_i h
      simp [h,eval_zero]
    · split
      · rfl
      · exact add_comm _ _

theorem sub_sound (x : Fin 6 → R) (a b : Tagged) :
    evaluate x (sub a b).2 = evaluate x a.2 - evaluate x b.2 := by
  unfold sub
  split
  · rename_i h
    simp [h,eval_zero]
  · split
    · rename_i h
      simp [z,leaf,evaluate,h.2]
    · rfl

theorem mul_sound (x : Fin 6 → R) (a b : Tagged) :
    evaluate x (mul a b).2 = evaluate x a.2 * evaluate x b.2 := by
  unfold mul
  split
  · rename_i h
    rcases h with h | h <;> simp [z,leaf,evaluate,h,zero]
  · split
    · rename_i h
      simp [h,eval_one]
    · split
      · rename_i h
        simp [h,eval_one]
      · split
        · rfl
        · exact mul_comm _ _

theorem normalize_sound (x : Fin 6 → R) (t : Tree) :
    evaluate x (normalize t).2 = evaluate x t := by
  induction t with
  | leaf p => rfl
  | add a b ha hb =>
    simp only [normalize,add_sound,ha,hb,evaluate]
  | sub a b ha hb =>
    simp only [normalize,sub_sound,ha,hb,evaluate]
  | mul a b ha hb =>
    simp only [normalize,mul_sound,ha,hb,evaluate]

end Sound
end Brent.Paper2.Nonlinear.DonorPackedCanonical
