import Brent.Paper2.Nonlinear.DonorPackedSlice
import Mathlib.Data.Int.GCD

/-! Content-normalized packing. Every raw coefficient is divisible by
the recursively computed content; a smaller radix is allowed only
when the checked coefficient bound is below content * radix. The
original signed integer is replayed unchanged, without trusting a
division or a numerical sample. -/

namespace Brent.Paper2.Nonlinear.DonorPackedContent
open scoped BigOperators
open Brent.Paper2.Archive
open DonorPackedSoundness
open DonorPackedTree (Tree)
set_option Elab.async false

def leafContent : S → ℤ
  | [] => 0
  | t :: ts => (Int.gcd t.coeff (leafContent ts) : ℤ)

def content : Tree → ℤ
  | .leaf p => leafContent p
  | .add a b | .sub a b => (Int.gcd (content a) (content b) : ℤ)
  | .mul a b => content a * content b

private theorem leafContent_dvd (p : S) (t : DonorSparseInteger.Term)
    (h : t ∈ p) : leafContent p ∣ t.coeff := by
  induction p with
  | nil => simp at h
  | cons u p ih =>
    rcases List.mem_cons.mp h with he | ht
    · subst u
      exact Int.gcd_dvd_left _ _
    · exact dvd_trans (Int.gcd_dvd_right _ _) (ih ht)

theorem content_dvd (t : Tree) (u : DonorSparseInteger.Term)
    (h : u ∈ DonorPackedTree.raw t) : content t ∣ u.coeff := by
  induction t generalizing u with
  | leaf p => exact leafContent_dvd p u h
  | add a b ha hb =>
    rcases List.mem_append.mp h with h | h
    · exact dvd_trans (Int.gcd_dvd_left _ _) (ha u h)
    · exact dvd_trans (Int.gcd_dvd_right _ _) (hb u h)
  | sub a b ha hb =>
    rcases List.mem_append.mp h with h | h
    · exact dvd_trans (Int.gcd_dvd_left _ _) (ha u h)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      change (Int.gcd (content a) (content b) : ℤ) ∣ -v.coeff
      exact Int.dvd_neg.mpr (dvd_trans (Int.gcd_dvd_right _ _) (hb v hv))
  | mul a b ha hb =>
    obtain ⟨v, hv, hu⟩ := List.mem_flatMap.mp h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    obtain ⟨x, hx⟩ := ha v hv
    obtain ⟨y, hy⟩ := hb w hw
    refine ⟨x * y, ?_⟩
    change v.coeff * w.coeff = (content a * content b) * (x * y)
    rw [hx, hy]
    ring

def positiveContent (t : Tree) : ℤ :=
  if 0 < content t then content t else 1

theorem positiveContent_pos (t : Tree) : 0 < positiveContent t := by
  unfold positiveContent
  split <;> omega

theorem positiveContent_dvd (t : Tree) (u : DonorSparseInteger.Term)
    (h : u ∈ DonorPackedTree.raw t) : positiveContent t ∣ u.coeff := by
  unfold positiveContent
  split
  · exact content_dvd t u h
  · exact one_dvd _

private theorem all_dvd_coeff (g : ℤ) (p : S) (d : E)
    (h : ∀ t ∈ p, g ∣ t.coeff) : g ∣ (formal p).coeff d := by
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [formal_cons, MvPolynomial.coeff_add]
    apply dvd_add
    · simp only [formalTerm, MvPolynomial.coeff_monomial]
      split
      · exact h t (by simp)
      · exact dvd_zero _
    · exact ih (fun u hu => h u (by simp [hu]))

theorem coeff_dvd (t : Tree) (d : E) :
    positiveContent t ∣ (formal (DonorPackedTree.raw t)).coeff d :=
  all_dvd_coeff _ _ _ (fun u h => positiveContent_dvd t u h)

/-- Signed radix uniqueness with a certified common coefficient divisor.
The proof uses a quotient only logically; the executable replay uses
the unscaled integer expression. -/
theorem zero_of_weighted_sum_content (p : P) (B g : ℤ)
    (hB : 1 < B) (hg : 0 < g) (weight : E → Nat)
    (hinj : Set.InjOn weight (↑p.support : Set E))
    (hdvd : ∀ d ∈ p.support, g ∣ p.coeff d)
    (hb : ∀ d ∈ p.support, |p.coeff d| < g * B)
    (hz : (∑ d ∈ p.support, p.coeff d * B ^ weight d) = 0) : p = 0 := by
  classical
  let c : E → ℤ := fun e =>
    if h : g ∣ p.coeff e then Classical.choose h else 0
  have hc (e : E) (he : e ∈ p.support) : p.coeff e = g * c e := by
    have h := hdvd e he
    simp only [c, dif_pos h]
    exact Classical.choose_spec h
  have hsmall (e : E) (he : e ∈ p.support) : |c e| < B := by
    have h := hb e he
    rw [hc e he, abs_mul, abs_of_pos hg] at h
    exact (mul_lt_mul_left hg).mp h
  have hz' : (∑ e ∈ p.support, c e * B ^ weight e) = 0 := by
    have h : g * (∑ e ∈ p.support, c e * B ^ weight e) =
        ∑ e ∈ p.support, p.coeff e * B ^ weight e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [← mul_assoc, ← hc e he]
    rw [hz] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt hg)
  by_contra hp
  have hs : p.support.Nonempty := by
    by_contra hn
    have he : p.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hp
    rw [MvPolynomial.as_sum p, he]
    simp
  obtain ⟨d, hd, hmin⟩ := Finset.exists_min_image p.support weight hs
  let q : ℤ := ∑ e ∈ p.support.erase d, c e * B ^ (weight e - weight d - 1)
  have hrest : (∑ e ∈ p.support.erase d, c e * B ^ weight e) =
      B ^ weight d * (B * q) := by
    unfold q
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    have hem := Finset.mem_erase.mp he
    have hne : weight e ≠ weight d := by
      intro hh
      exact hem.1 (hinj hem.2 hd hh)
    have hlt : weight d < weight e :=
      lt_of_le_of_ne (hmin e hem.2) (Ne.symm hne)
    have hpow : weight e = weight d + 1 + (weight e - weight d - 1) := by omega
    conv_lhs => rw [hpow, pow_add, pow_add, pow_one]
    ring
  have heq := Finset.sum_erase_add p.support (fun e => c e * B ^ weight e) hd
  rw [hrest, hz'] at heq
  have hf : B ^ weight d * (c d + B * q) = 0 := by
    calc
      _ = B ^ weight d * (B * q) + c d * B ^ weight d := by ring
      _ = 0 := heq
  have hzero : c d + B * q = 0 :=
    (mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ (by omega))
  have hbd := abs_lt.mp (hsmall d hd)
  have hd0 := DonorPackedDigits.digit_zero B (c d) q hB hbd.1 hbd.2 hzero
  exact (MvPolynomial.mem_support_iff.mp hd) (by rw [hc d hd, hd0, mul_zero])

theorem zero_of_packed_content (p : P) (B g : ℤ) (hB : 1 < B) (hg : 0 < g)
    (lo hi : Fin 6 → Nat) (hw : WidthOK lo hi)
    (hs : ∀ d ∈ p.support, InBox lo hi d)
    (hdvd : ∀ d ∈ p.support, g ∣ p.coeff d)
    (hb : ∀ d ∈ p.support, |p.coeff d| < g * B)
    (hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates B) p = 0) : p = 0 := by
  apply zero_of_weighted_sum_content p B g hB hg key
  · intro a ha b hb' h
    exact key_injective_box lo hi hw a b (hs a ha) (hs b hb') h
  · exact hdvd
  · exact hb
  · conv at hz => lhs; arg 1; rw [MvPolynomial.as_sum p]
    simpa only [map_sum, monomial_eval_key] using hz

def bitsOf (b g : ℤ) : Nat :=
  max 1 ((b.natAbs / g.natAbs).log2 + 1)

def bits (t : Tree) : Nat :=
  bitsOf (DonorPackedSlice.bound t) (positiveContent t)

def radix (t : Tree) : ℤ := 2 ^ bits t

/-- Compute each tree summary once and reuse it for both the radix
selection and the exact certificate checks. -/
def check (t : Tree) : Bool :=
  let b := DonorPackedSlice.bound t
  let g := positiveContent t
  let n := bitsOf b g
  let B : ℤ := 2 ^ n
  let box := DonorPackedTree.box t
  decide (1 < B ∧ 0 < g ∧ b < g * B ∧ WidthOK box.lo box.hi) &&
    decide ((DonorPackedTree.packedBits n t).value = 0)

theorem evaluate_zero_of_check {R : Type*} [CommRing R]
    (x : Fin 6 → R) (t : Tree) (h : check t = true) :
    DonorPackedTree.evaluate x t = 0 := by
  have hh : (1 < radix t ∧ 0 < positiveContent t ∧
      DonorPackedSlice.bound t < positiveContent t * radix t ∧
      WidthOK (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi) ∧
      (DonorPackedTree.packed (radix t) t).value = 0 := by
    simpa [check, Bool.and_eq_true, DonorPackedTree.packedBits_eq, radix, bits] using h
  have hz : MvPolynomial.eval₂Hom (RingHom.id ℤ) (coordinates (radix t))
      (formal (DonorPackedTree.raw t)) = 0 := by
    have hid : Int.castRingHom ℤ = RingHom.id ℤ := by ext n; simp
    rw [← hid, eval_formal, DonorPackedTree.evaluate_raw, ← DonorPackedTree.unpack_packed]
    simp [DonorPackedTree.unpack, hh.2]
  have hf := zero_of_packed_content (formal (DonorPackedTree.raw t))
    (radix t) (positiveContent t) hh.1.1 hh.1.2.1
    (DonorPackedTree.box t).lo (DonorPackedTree.box t).hi
    hh.1.2.2.2 (DonorPackedTree.support_in_box t) (fun d _ => coeff_dvd t d)
    (fun d _ => (DonorPackedSlice.bound_sound t d).trans_lt hh.1.2.2.1) hz
  have he := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hf
  simpa only [eval_formal, DonorPackedTree.evaluate_raw, map_zero] using he

end Brent.Paper2.Nonlinear.DonorPackedContent
