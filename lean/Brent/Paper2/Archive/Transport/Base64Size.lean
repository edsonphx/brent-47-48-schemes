import Brent.Paper2.Archive.Transport.Base64Evaluation
import Lean.Elab.Tactic.Omega

/-! The byte count of the original base64 decoder depends only on the number
of nonpadding characters. The proof tracks the bit residue of its unchanged
decoder through the verified reversed-list evaluation. -/

namespace Brent.Paper2.Archive.ActualTransport.Base64Evaluation

private theorem reverseStep_residue_lt (a : List Nat × Nat × Nat) (c : Char)
    (ha : a.2.1 < 8) : (reverseStep a c).2.1 < 8 := by
  rcases a with ⟨xs, n, x⟩
  change n < 8 at ha
  by_cases hc : c != '='
  · by_cases hn : n + 6 ≥ 8
    · simp only [reverseStep, hc, if_pos, hn]
      omega
    · simp only [reverseStep, hc, if_pos, hn, if_false]
      omega
  · simpa only [reverseStep, hc, if_false] using ha

private theorem reverseStep_balance (a : List Nat × Nat × Nat) (c : Char) :
    8 * (reverseStep a c).1.length + (reverseStep a c).2.1 =
      8 * a.1.length + a.2.1 + (if c != '=' then 6 else 0) := by
  rcases a with ⟨xs, n, x⟩
  by_cases hc : c != '='
  · by_cases hn : n + 6 ≥ 8
    · simp [reverseStep, hc, hn]
      omega
    · simp [reverseStep, hc, hn]
      omega
  · simp [reverseStep, hc]

theorem fold_residue_balance (chars : List Char) (a : List Nat × Nat × Nat)
    (ha : a.2.1 < 8) :
    (chars.foldl reverseStep a).2.1 < 8 ∧
      8 * (chars.foldl reverseStep a).1.length + (chars.foldl reverseStep a).2.1 =
        8 * a.1.length + a.2.1 + 6 * (chars.filter (fun c => c != '=')).length := by
  induction chars generalizing a with
  | nil =>
    simp only [List.foldl_nil, List.filter_nil, List.length_nil,
      Nat.mul_zero, Nat.add_zero]
    exact ⟨ha, trivial⟩
  | cons c chars ih =>
    have ht := ih (reverseStep a c) (reverseStep_residue_lt a c ha)
    have hs := reverseStep_balance a c
    refine ⟨ht.1, ?_⟩
    simp only [List.foldl_cons]
    by_cases hc : c != '='
    · simp [hc] at hs
      simp [hc]
      omega
    · simp [hc] at hs
      simp [hc]
      omega

theorem decodeChars_size (chars : List Char) :
    (decodeChars chars).size = 6 * (chars.filter (fun c => c != '=')).length / 8 := by
  have h := fold_residue_balance chars ([], 0, 0) (by decide)
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at h
  simp only [decodeChars, List.size_toArray, List.length_reverse]
  omega

theorem decode64_size (s : String) :
    (decode64 s).size = 6 * (s.toList.filter (fun c => c != '=')).length / 8 := by
  rw [decode64_eq_chars, decodeChars_size]

end Brent.Paper2.Archive.ActualTransport.Base64Evaluation
