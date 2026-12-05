import Mathlib.Tactic

/-! Candidate kernel foundation for the donor-only packed certificate.
This is a signed radix lemma, not the completed expression-to-polynomial
binding. No production module imports it yet. -/

namespace Brent.Paper2.Nonlinear.DonorPackedDigits

def encode (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + B * encode B as

/-- A bounded signed digit which is divisible by the radix must vanish.
The strict bound is on each digit; no nonnegativity assumption is needed. -/
theorem digit_zero (B a q : ℤ) (hB : 1 < B)
    (ha₁ : -B < a) (ha₂ : a < B)
    (h : a + B * q = 0) : a = 0 := by
  by_cases hq : q = 0
  · simpa [hq] using h
  · rcases lt_or_gt_of_ne hq with hn | hp
    · have hle : q ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ B by omega)
      nlinarith only [h, ha₂, hm]
    · have hle : 1 ≤ q := by omega
      have hm := mul_le_mul_of_nonneg_left hle (show 0 ≤ B by omega)
      nlinarith only [h, ha₁, hm]

/-- Exact zero test for a finite signed-digit expansion. -/
theorem all_zero_of_encode_zero (B : ℤ) (hB : 1 < B)
    (as : List ℤ) (hb : ∀ a ∈ as, -B < a ∧ a < B)
    (hz : encode B as = 0) : ∀ a ∈ as, a = 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have ha := hb a (by simp)
    have h : a + B * encode B as = 0 := hz
    have ha0 := digit_zero B a (encode B as) hB ha.1 ha.2 h
    have hm : B * encode B as = 0 := by simpa [ha0] using h
    have ht : encode B as = 0 := by
      rcases mul_eq_zero.mp hm with hzero | ht
      · omega
      · exact ht
    have hb' : ∀ x ∈ as, -B < x ∧ x < B := by
      intro x hx
      exact hb x (by simp [hx])
    have htail := ih hb' ht
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha0
    · exact htail x hx


/-- Divisibility by an integer content is preserved by the packed sum. -/
theorem content_dvd_encode (B g : ℤ) (as : List ℤ)
    (hd : ∀ a ∈ as, g ∣ a) : g ∣ encode B as := by
  induction as with
  | nil => exact ⟨0, by simp [encode]⟩
  | cons a as ih =>
    obtain ⟨x, hx⟩ := hd a (by simp)
    obtain ⟨y, hy⟩ := ih (fun t ht => hd t (by simp [ht]))
    refine ⟨x + B * y, ?_⟩
    simp only [encode, hx, hy]
    ring

/-- One may use a radix exceeding the maximum coefficient divided by its
certified common content. The original expression is evaluated without
division, so no exact division of an intermediate packed integer is needed. -/
theorem all_zero_of_content_encode_zero (B g : ℤ)
    (hB : 1 < B) (hg : 0 < g) (as : List ℤ)
    (hd : ∀ a ∈ as, g ∣ a)
    (hb : ∀ a ∈ as, -(g * B) < a ∧ a < g * B)
    (hz : encode B as = 0) : ∀ a ∈ as, a = 0 := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have hd' : ∀ t ∈ as, g ∣ t := fun t ht => hd t (by simp [ht])
    have hb' : ∀ t ∈ as, -(g * B) < t ∧ t < g * B :=
      fun t ht => hb t (by simp [ht])
    have ha := hb a (by simp)
    obtain ⟨x, hx⟩ := hd a (by simp)
    obtain ⟨y, hy⟩ := content_dvd_encode B g as hd'
    have he : a + B * encode B as = 0 := hz
    have hp : g * (x + B * y) = 0 := by
      calc
        g * (x + B * y) = g * x + B * (g * y) := by ring
        _ = a + B * encode B as := by rw [← hx, ← hy]
        _ = 0 := he
    have he' : x + B * y = 0 :=
      (mul_eq_zero.mp hp).resolve_left (ne_of_gt hg)
    have hxl : -B < x := by
      by_contra! hle
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hg)
      nlinarith only [hm, ha.1, hx]
    have hxu : x < B := by
      by_contra! hle
      have hm := mul_le_mul_of_nonneg_left hle (le_of_lt hg)
      nlinarith only [hm, ha.2, hx]
    have hx0 := digit_zero B x y hB hxl hxu he'
    have ha0 : a = 0 := by rw [hx, hx0, mul_zero]
    have hm : B * encode B as = 0 := by simpa [ha0] using he
    have ht : encode B as = 0 :=
      (mul_eq_zero.mp hm).resolve_left (by omega)
    have htail := ih hd' hb' ht
    intro t ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ha0
    · exact htail t ht'

/-- A single coefficient of a convolution is a sum of products. Bound
one factor by its maximum and sum the absolute values of the other.
This applies also to the convolution within each fixed (z,w) slice. -/
theorem abs_sum_products_le (xs : List (ℤ × ℤ)) (M : ℤ)
    (hb : ∀ x ∈ xs, |x.2| ≤ M) :
    |(xs.map (fun x => x.1 * x.2)).sum| ≤
      M * (xs.map (fun x => |x.1|)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hb x (by simp)
    have ht := ih (fun t ht => hb t (by simp [ht]))
    have hx' : |x.1 * x.2| ≤ M * |x.1| := by
      rw [abs_mul, mul_comm M]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    simp only [List.map_cons, List.sum_cons, mul_add]
    exact (abs_add_le _ _).trans (add_le_add hx' ht)

end Brent.Paper2.Nonlinear.DonorPackedDigits
