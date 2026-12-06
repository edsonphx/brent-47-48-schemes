import Brent.Paper2.Archive.Transport.Base64Evaluation

/-! Exact composition of base64 decoder states at original packed-block
boundaries. No property of a particular input string is assumed. -/

namespace Brent.Paper2.Archive.ActualTransport.Base64Evaluation

def appendOutput (previous : List Nat) (s : List Nat × Nat × Nat) : List Nat × Nat × Nat :=
  (s.1 ++ previous,s.2.1,s.2.2)

theorem reverseStep_appendOutput (previous : List Nat) (s : List Nat × Nat × Nat) (c : Char) :
    reverseStep (appendOutput previous s) c = appendOutput previous (reverseStep s c) := by
  cases s with
  | mk out nx =>
    cases nx with
    | mk n x =>
      by_cases hc : c != '='
      · by_cases hn : n+6≥8
        · simp [reverseStep,appendOutput,hc,hn]
        · simp [reverseStep,appendOutput,hc,hn]
      · simp [reverseStep,appendOutput,hc]

theorem fold_appendOutput (previous : List Nat) (chars : List Char) (n x : Nat) :
    chars.foldl reverseStep (previous,n,x) =
      appendOutput previous (chars.foldl reverseStep ([],n,x)) := by
  exact List.foldl_hom (appendOutput previous) (l := chars) (init := ([],n,x))
    (reverseStep_appendOutput previous)

theorem combine_chunks {cs ds : List Char} {bs bt : List Nat} {n x : Nat}
    (hcs : cs.foldl reverseStep ([],0,0) = (bs,0,0))
    (hds : ds.foldl reverseStep ([],0,0) = (bt,n,x)) :
    (cs ++ ds).foldl reverseStep ([],0,0) = (bt ++ bs,n,x) := by
  rw [List.foldl_append,hcs]
  exact (fold_appendOutput bs ds 0 0).trans (congrArg (appendOutput bs) hds)

theorem combine_bytes {cs ds : List Char} {bs bt : List Nat} {n x : Nat}
    (hcs : cs.foldl reverseStep ([],0,0) = (bs.reverse,0,0))
    (hds : ds.foldl reverseStep ([],0,0) = (bt.reverse,n,x)) :
    (cs ++ ds).foldl reverseStep ([],0,0) = ((bs ++ bt).reverse,n,x) := by
  exact (combine_chunks hcs hds).trans
    (congrArg (fun ys : List Nat => (ys,n,x)) (show (bs ++ bt).reverse = bt.reverse ++ bs.reverse from List.reverse_append).symm)

theorem decodeChars_of_state {chars : List Char} {bs : List Nat} {n x : Nat}
    (h : chars.foldl reverseStep ([],0,0) = (bs.reverse,n,x)) :
    decodeChars chars = bs.toArray := by
  exact (congrArg (fun s : List Nat × Nat × Nat => s.1.reverse.toArray) h).trans
    (congrArg List.toArray (List.reverse_reverse bs))

end Brent.Paper2.Archive.ActualTransport.Base64Evaluation
