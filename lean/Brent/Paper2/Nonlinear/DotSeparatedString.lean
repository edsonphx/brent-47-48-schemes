import Init.Data.String.Legacy
import Lean.Elab.Tactic.Omega

/-! A structurally recursive evaluator for dot-separated strings,
proved equal to the unchanged legacy `String.splitOn` operation on
every string. Explicit fuel removes the well-founded proof from closed
kernel computations; it does not alter the archive's interpretation. -/
namespace Brent.Paper2.Nonlinear.DotSeparatedString

private theorem legacy_step (s : String) (b i : String.Pos.Raw) (r : List String) :
    String.splitOnAux s "." b i 0 r =
      if i.atEnd s then (b.extract s i :: r).reverse else
        if i.get s == '.' then
          String.splitOnAux s "." (i.next s) (i.next s) 0 (b.extract s i :: r)
        else String.splitOnAux s "." b (i.next s) 0 r := by
  have hg : (0 : String.Pos.Raw).get "." = '.' := by decide
  have hn : (0 : String.Pos.Raw).next "." = ⟨1⟩ := by decide
  have he : (⟨1⟩ : String.Pos.Raw).atEnd "." = true := by decide
  rw [String.splitOnAux]
  simp only [hg, hn, he, Bool.true_eq, if_true, String.Pos.Raw.unoffsetBy_zero]
  by_cases hi : i.atEnd s = true
  · simp [hi]
  · simp only [if_neg hi]
    by_cases hc : i.get s = '.'
    · have hp : (i.next s).unoffsetBy ⟨1⟩ = i := by
        simp only [String.Pos.Raw.next, hc]
        apply String.Pos.Raw.ext
        change i.byteIdx + 1 - 1 = i.byteIdx
        omega
      simp [hc, hp]
    · simp [hc]

def splitFuel (s : String) : Nat → String.Pos.Raw → String.Pos.Raw →
    List String → List String
  | 0, _, _, _ => []
  | n + 1, b, i, r =>
      if i.atEnd s then (b.extract s i :: r).reverse else
        if i.get s == '.' then
          splitFuel s n (i.next s) (i.next s) (b.extract s i :: r)
        else splitFuel s n b (i.next s) r

theorem splitFuel_exact (s : String) (n : Nat) (b i : String.Pos.Raw)
    (r : List String) (h : s.utf8ByteSize - i.byteIdx < n) :
    String.splitOnAux s "." b i 0 r = splitFuel s n b i r := by
  induction n generalizing b i r with
  | zero => omega
  | succ n ih =>
      rw [legacy_step, splitFuel]
      by_cases hi : i.atEnd s = true
      · simp [hi]
      · have hb : i.byteIdx < s.utf8ByteSize := by
          simp only [String.Pos.Raw.atEnd, decide_eq_true_eq] at hi
          omega
        have hn : s.utf8ByteSize - (i.next s).byteIdx < n := by
          have hx := String.Pos.Raw.byteIdx_lt_byteIdx_next s i
          omega
        simp only [if_neg hi]
        split
        · exact ih (i.next s) (i.next s) (b.extract s i :: r) hn
        · exact ih b (i.next s) r hn

def split (s : String) : List String :=
  splitFuel s (s.utf8ByteSize + 1) 0 0 []

/-- Exact agreement for arbitrary UTF-8 input, including empty
fields and a trailing delimiter. -/
theorem split_eq_splitOn (s : String) : split s = s.splitOn "." := by
  change splitFuel s (s.utf8ByteSize + 1) 0 0 [] =
    String.splitOnAux s "." 0 0 0 []
  exact (splitFuel_exact s _ 0 0 [] (by simp)).symm

end Brent.Paper2.Nonlinear.DotSeparatedString
