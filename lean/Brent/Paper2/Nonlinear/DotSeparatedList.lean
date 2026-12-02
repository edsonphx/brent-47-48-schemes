import Brent.Paper2.Nonlinear.DotSeparatedString
import Batteries.Data.String.Lemmas

/-! Exact streaming evaluation of the original dot-separated string
operation. The UTF-8 input is decoded once; subsequent splitting is
structural recursion on its character list. -/
namespace Brent.Paper2.Nonlinear.DotSeparatedList

open DotSeparatedString

private theorem splitFuel_eq_splitAux (s : String) (n : Nat)
    (b i : String.Pos.Raw) (r : List String)
    (h : s.utf8ByteSize - i.byteIdx < n) :
    splitFuel s n b i r = String.splitAux s (· == '.') b i r := by
  induction n generalizing b i r with
  | zero => omega
  | succ n ih =>
      rw [splitFuel, String.splitAux]
      by_cases hi : i.atEnd s = true
      · simp [hi]
      · have hn : s.utf8ByteSize - (i.next s).byteIdx < n := by
          have hb : i.byteIdx < s.utf8ByteSize := by
            simp only [String.Pos.Raw.atEnd, decide_eq_true_eq] at hi
            omega
          have hx := String.Pos.Raw.byteIdx_lt_byteIdx_next s i
          omega
        simp only [if_neg hi, dif_neg hi]
        split
        · exact ih (i.next s) (i.next s) (b.extract s i :: r) hn
        · exact ih b (i.next s) r hn

/-- Every archived dot-separated string agrees with the character-list
split, including empty strings, repeated separators, and UTF-8 input. -/
theorem splitOn_eq_list (s : String) :
    s.splitOn "." =
      (List.splitOnP (· == '.') s.toList).map String.ofList := by
  rw [← split_eq_splitOn, split,
    splitFuel_eq_splitAux s _ 0 0 [] (by simp)]
  exact String.splitToList_of_valid s (· == '.')

end Brent.Paper2.Nonlinear.DotSeparatedList
