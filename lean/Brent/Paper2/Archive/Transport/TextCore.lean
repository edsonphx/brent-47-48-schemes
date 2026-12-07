import Brent.Paper2.Archive.Transport.DecompressionCore

/-! The original transport text parser, separated from rational-polynomial
operations. All declaration bodies and names are retained from `Decode`. -/

namespace Brent.Paper2.Archive.ActualTransport

/-- Process the bytes from right to left using a tail-recursive left fold.
This retains empty fields (including a trailing delimiter) and exactly the
same ordering as the original right fold. In particular the 32892-byte
archive need not build a right-fold call stack. -/
def split (delimiter : Nat) (xs : List Nat) : List (List Nat) :=
  xs.reverse.foldl (fun acc c =>
    if c=delimiter then []::acc
    else match acc with
      | [] => [[c]]
      | a::as => (c::a)::as) [[]]

/-- The change of evaluation strategy preserves the decoder on every
input, not just on the archived payload. -/
theorem split_eq_foldr (delimiter : Nat) (xs : List Nat) :
    split delimiter xs =
      xs.foldr (fun c acc =>
        if c=delimiter then []::acc
        else match acc with
          | [] => [[c]]
          | a::as => (c::a)::as) [[]] := by
  unfold split
  exact List.foldl_reverse

def lines : Array (List Nat) := (split 10 raw.toList).toArray

def numberDigit (c : Nat) : Nat :=
  if 48≤c ∧ c≤57 then c-48
  else if 65≤c ∧ c≤90 then c-65+10
  else if 97≤c ∧ c≤122 then c-97+36
  else if c=45 then 62 else 63

def number (xs : List Nat) : Nat :=
  xs.foldl (fun n c => 64*n+numberDigit c) 0

def signed (n : Nat) : Int :=
  if n%2=0 then Int.ofNat (n/2) else -(Int.ofNat (n/2+1))

end Brent.Paper2.Archive.ActualTransport
