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

end Brent.Paper2.Nonlinear.DonorPackedDigits
