import Brent.Paper2.SymmetryClassification.Rank.Soundness

/-! Exact bounded signed-radix verification of all 4096 coordinates
of an integer Jacobian-tail product at once. The generic encoding
lemmas follow the independent JET_CERTIFICATE signed-radix argument, but this
module deliberately does not import JET_CERTIFICATE's coefficient archives.
No reduction modulo a prime is used to establish an integer zero. -/
namespace Brent.Paper2.SymmetryClassification.Rank.PackedProduct
open Brent
open scoped BigOperators

def signedPack (B : Int) : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n+1, f => f 0 + B * signedPack B n (fun i => f i.succ)

theorem signedPack_zero_fun (B : Int) (n : Nat) :
    signedPack B n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [signedPack,ih]

theorem signedPack_add (B : Int) (n : Nat) (f g : Fin n → Int) :
    signedPack B n (fun i => f i + g i) =
      signedPack B n f + signedPack B n g := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    simp only [signedPack,ih]
    ring

theorem signedPack_scale (B a : Int) (n : Nat) (f : Fin n → Int) :
    signedPack B n (fun i => a * f i) = a * signedPack B n f := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    simp only [signedPack,ih]
    ring

theorem signedPack_sum {I : Type*} (S : Finset I) (B : Int) (n : Nat)
    (f : I → Fin n → Int) :
    signedPack B n (fun i => ∑ j ∈ S, f j i) =
      ∑ j ∈ S, signedPack B n (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [signedPack_zero_fun]
  | @insert a S ha ih =>
    simp only [Finset.sum_insert ha,signedPack_add,ih]

/-- Signed digits of magnitude below the positive radix have no
nontrivial zero packed expansion. -/
theorem signedPack_zero (B : Int) (hB : 0 < B) (n : Nat) (f : Fin n → Int)
    (hf : ∀ i, |f i| < B) (hz : signedPack B n f = 0) :
    ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let t := signedPack B n (fun i => f i.succ)
    have h0 : f 0 + B*t = 0 := hz
    have ht : t = 0 := by
      by_contra hn
      have hp : 0 < |t| := abs_pos.mpr hn
      have h1 : 1 ≤ |t| := by omega
      have hmul : B ≤ B*|t| := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hB.le
      have heq : f 0 = -(B*t) := by linarith
      have habs : |f 0| = B*|t| := by rw [heq,abs_neg,abs_mul,abs_of_pos hB]
      have hb := hf 0
      rw [habs] at hb
      exact (not_lt_of_ge hmul) hb
    have hfirst : f 0 = 0 := by simpa [ht] using h0
    intro i
    refine Fin.cases hfirst (fun j => ?_) i
    exact ih (fun j => f j.succ) (fun j => hf j.succ) ht j

/-- The absolute bound on a signed packed block, needed to decode
successive tensor axes without mixing coefficients. -/
theorem signedPack_abs_lt_pow (B : Int) (hB : 0 < B) (n : Nat)
    (f : Fin n → Int) (hf : ∀ i, |f i| < B) :
    |signedPack B n f| < B^n := by
  induction n with
  | zero => simp [signedPack]
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => hf i.succ)
    have h0 : |f 0| ≤ B-1 := by have h := hf 0; omega
    have h1 : |signedPack B n (fun i => f i.succ)| ≤ B^n-1 := by omega
    rw [signedPack,pow_succ]
    calc
      |f 0 + B * signedPack B n (fun i => f i.succ)| ≤
          |f 0| + |B * signedPack B n (fun i => f i.succ)| := abs_add_le _ _
      _ ≤ (B-1) + B*(B^n-1) := by
        rw [abs_mul,abs_of_pos hB]
        exact add_le_add h0 (mul_le_mul_of_nonneg_left h1 hB.le)
      _ < B^n * B := by ring_nf; omega

abbrev Axis := Fin 16

def axisEntry : Axis ≃ MatEntry := (finProdFinEquiv : MatEntry ≃ Fin (4*4)).symm

/-- U, V, W axes are disjoint: powers have strides 256, 16 and 1.
No enormous dense 4096 by 2304 matrix is introduced. -/
def packCube (B : Int) (f : Axis → Axis → Axis → Int) : Int :=
  signedPack (B^256) 16 (fun a =>
    signedPack (B^16) 16 (fun b =>
      signedPack B 16 (f a b)))

theorem packCube_sum {I : Type*} (S : Finset I) (B : Int)
    (f : I → Axis → Axis → Axis → Int) :
    packCube B (fun a b c => ∑ j ∈ S, f j a b c) =
      ∑ j ∈ S, packCube B (f j) := by
  simp only [packCube,signedPack_sum]

theorem packCube_add (B : Int) (f g : Axis → Axis → Axis → Int) :
    packCube B (fun a b c => f a b c + g a b c) =
      packCube B f + packCube B g := by
  simp only [packCube,signedPack_add]

theorem packCube_product (B : Int) (u v w : Axis → Int) :
    packCube B (fun a b c => u a * v b * w c) =
      signedPack (B^256) 16 u * signedPack (B^16) 16 v * signedPack B 16 w := by
  unfold packCube
  have h (a b : Axis) : signedPack B 16 (fun c => u a * v b * w c) =
      (u a * v b) * signedPack B 16 w :=
    signedPack_scale B (u a * v b) 16 w
  simp_rw [h]
  have h' (a : Axis) : signedPack (B^16) 16
      (fun b => (u a * v b) * signedPack B 16 w) =
        (u a * signedPack B 16 w) * signedPack (B^16) 16 v := by
    have he : (fun b => (u a * v b) * signedPack B 16 w) =
        (fun b => (u a * signedPack B 16 w) * v b) := by
      funext b
      ring
    rw [he,signedPack_scale]
  simp_rw [h']
  have he : (fun a => (u a * signedPack B 16 w) * signedPack (B^16) 16 v) =
      (fun a => (signedPack B 16 w * signedPack (B^16) 16 v) * u a) := by
    funext a
    ring
  rw [he,signedPack_scale]
  ring

theorem packCube_zero (B : Int) (hB : 0 < B)
    (f : Axis → Axis → Axis → Int)
    (hf : ∀ a b c, |f a b c| < B) (hz : packCube B f = 0) :
    ∀ a b c, f a b c = 0 := by
  have hB16 : 0 < B^16 := pow_pos hB _
  have hB256 : 0 < B^256 := pow_pos hB _
  have hinner (a b : Axis) : |signedPack B 16 (f a b)| < B^16 :=
    signedPack_abs_lt_pow B hB 16 (f a b) (hf a b)
  have hmid (a : Axis) :
      |signedPack (B^16) 16 (fun b => signedPack B 16 (f a b))| < B^256 := by
    have h := signedPack_abs_lt_pow (B^16) hB16 16
      (fun b => signedPack B 16 (f a b)) (hinner a)
    rwa [← pow_mul] at h
  have ha := signedPack_zero (B^256) hB256 16
    (fun a => signedPack (B^16) 16 (fun b => signedPack B 16 (f a b))) hmid hz
  intro a b c
  have hb := signedPack_zero (B^16) hB16 16
    (fun b => signedPack B 16 (f a b)) (hinner a) (ha a)
  exact signedPack_zero B hB 16 (f a b) (hf a b) (hb b) c


def PointBound (A : Int) (p : PInt) : Prop :=
  ∀ (s : Term48) (a : MatEntry),
    |p.u s a| ≤ A ∧ |p.v s a| ≤ A ∧ |p.w s a| ≤ A

def TailBound (C : Int) (v : Array Int) : Prop :=
  ∀ (s : Term48) (m : Mode) (a : MatEntry),
    |v.getD (variableNumber 48 (s,m,a)).val 0| ≤ C

private theorem triple_bound (a b c A C : Int)
    (hA : 0 ≤ A) (ha : |a| ≤ A) (hb : |b| ≤ A) (hc : |c| ≤ C) :
    |a*b*c| ≤ A*A*C := by
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul ha hb (abs_nonneg _) hA)
    hc (abs_nonneg _) (mul_nonneg hA hA)

theorem evalTail_bound (A C B : Int) (p : PInt) (v : Array Int)
    (hA : 0 ≤ A) (hp : PointBound A p) (hv : TailBound C v)
    (hB : 144*A*A*C < B) (e : E48) : |evalTail p v e| < B := by
  unfold evalTail evalRow
  calc
    |∑ s : Term48,
        (p.v s e.2.1 * p.w s e.2.2 *
            v.getD (variableNumber 48 (s,.u,e.1)).val 0 +
         p.u s e.1 * p.w s e.2.2 *
            v.getD (variableNumber 48 (s,.v,e.2.1)).val 0 +
         p.u s e.1 * p.v s e.2.1 *
            v.getD (variableNumber 48 (s,.w,e.2.2)).val 0)| ≤
      ∑ s : Term48,
        |p.v s e.2.1 * p.w s e.2.2 *
            v.getD (variableNumber 48 (s,.u,e.1)).val 0 +
         p.u s e.1 * p.w s e.2.2 *
            v.getD (variableNumber 48 (s,.v,e.2.1)).val 0 +
         p.u s e.1 * p.v s e.2.1 *
            v.getD (variableNumber 48 (s,.w,e.2.2)).val 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s : Term48, 3*(A*A*C) := by
      apply Finset.sum_le_sum
      intro s _
      let a := p.v s e.2.1 * p.w s e.2.2 *
        v.getD (variableNumber 48 (s,.u,e.1)).val 0
      let b := p.u s e.1 * p.w s e.2.2 *
        v.getD (variableNumber 48 (s,.v,e.2.1)).val 0
      let c := p.u s e.1 * p.v s e.2.1 *
        v.getD (variableNumber 48 (s,.w,e.2.2)).val 0
      change |a+b+c| ≤ _
      have ha : |a| ≤ A*A*C := triple_bound _ _ _ A C hA
        (hp s e.2.1).2.1 (hp s e.2.2).2.2 (hv s .u e.1)
      have hb : |b| ≤ A*A*C := triple_bound _ _ _ A C hA
        (hp s e.1).1 (hp s e.2.2).2.2 (hv s .v e.2.1)
      have hc : |c| ≤ A*A*C := triple_bound _ _ _ A C hA
        (hp s e.1).1 (hp s e.2.1).2.1 (hv s .w e.2.2)
      calc
        |a+b+c| ≤ |a+b|+|c| := abs_add_le _ _
        _ ≤ (|a|+|b|)+|c| := add_le_add_right (abs_add_le _ _) _
        _ ≤ (A*A*C + A*A*C) + A*A*C := add_le_add (add_le_add ha hb) hc
        _ = 3*(A*A*C) := by ring
    _ = 144*A*A*C := by simp [nsmul_eq_mul] <;> ring
    _ < B := hB

def packMode (B : Int) (m : Mode) (f : MatEntry → Int) : Int :=
  signedPack (match m with
    | .u => B^256
    | .v => B^16
    | .w => B) 16 (fun a => f (axisEntry a))

def packedTerm (B : Int) (p : PInt) (v : Array Int) (s : Term48) : Int :=
  let du := packMode B .u (fun a => v.getD (variableNumber 48 (s,.u,a)).val 0)
  let dv := packMode B .v (fun a => v.getD (variableNumber 48 (s,.v,a)).val 0)
  let dw := packMode B .w (fun a => v.getD (variableNumber 48 (s,.w,a)).val 0)
  let u := packMode B .u (p.u s)
  let w := packMode B .w (p.w s)
  let q := packMode B .v (p.v s)
  du*q*w + u*dv*w + u*q*dw

def packedTail (B : Int) (p : PInt) (v : Array Int) : Int :=
  ∑ s : Term48, packedTerm B p v s

theorem packedTail_eq (B : Int) (p : PInt) (v : Array Int) :
    packCube B (fun a b c => evalTail p v (axisEntry a,axisEntry b,axisEntry c)) =
      packedTail B p v := by
  simp only [evalTail,evalRow,packCube_sum,packedTail]
  apply Finset.sum_congr rfl
  intro s _
  let du : Axis → Int := fun a => v.getD (variableNumber 48 (s,.u,axisEntry a)).val 0
  let dv : Axis → Int := fun a => v.getD (variableNumber 48 (s,.v,axisEntry a)).val 0
  let dw : Axis → Int := fun a => v.getD (variableNumber 48 (s,.w,axisEntry a)).val 0
  let u : Axis → Int := fun a => p.u s (axisEntry a)
  let q : Axis → Int := fun a => p.v s (axisEntry a)
  let w : Axis → Int := fun a => p.w s (axisEntry a)
  change packCube B (fun a b c =>
      q b*w c*du a + u a*w c*dv b + u a*q b*dw c) = _
  have he : (fun a b c => q b*w c*du a + u a*w c*dv b + u a*q b*dw c) =
      (fun a b c => du a*q b*w c + u a*dv b*w c + u a*q b*dw c) := by
    funext a b c
    ring
  rw [he,packCube_add,packCube_add,packCube_product,packCube_product,packCube_product] <;> rfl

/-- A checked bound and a single exact signed-radix equality imply
the original integer Jacobian product identity, for every coordinate. -/
theorem evalTail_zero (A C B : Int) (p : PInt) (v : Array Int)
    (hA : 0 ≤ A) (hpos : 0 < B)
    (hp : PointBound A p) (hv : TailBound C v)
    (hB : 144*A*A*C < B) (hz : packedTail B p v = 0) (e : E48) :
    evalTail p v e = 0 := by
  have h := packCube_zero B hpos
    (fun a b c => evalTail p v (axisEntry a,axisEntry b,axisEntry c))
    (fun a b c => evalTail_bound A C B p v hA hp hv hB _)
    ((packedTail_eq B p v).trans hz)
  obtain ⟨a,b,c⟩ := e
  simpa only [Equiv.apply_symm_apply] using
    h (axisEntry.symm a) (axisEntry.symm b) (axisEntry.symm c)

end Brent.Paper2.SymmetryClassification.Rank.PackedProduct

#print axioms Brent.Paper2.SymmetryClassification.Rank.PackedProduct.evalTail_zero
