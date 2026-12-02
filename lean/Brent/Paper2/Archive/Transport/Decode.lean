import Brent.Paper2.Archive.TransportCheck
import Brent.Paper2.Archive.Transport.Packed0
import Brent.Paper2.Archive.Transport.Packed1
import Brent.Paper2.Archive.Transport.Packed2
import Brent.Paper2.Archive.Transport.Packed3
import Brent.Paper2.Archive.Transport.Packed4
import Brent.Paper2.Archive.Transport.Packed5
import Brent.Paper2.Archive.Transport.Packed6
import Brent.Paper2.Archive.Transport.Packed7

/-! Pure Lean decoding of exact rational factorized coefficient data.
The packed blocks contain 266 integer polynomials (4756 monomials),
512 tensor fractions, 198 vector-field fractions, and two clearing
polynomials. Compression affects only data representation: every
algebraic identity is independently checked by SparseRat in Lean. -/
namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck

def payload : String :=
  packed0 ++ packed1 ++ packed2 ++ packed3 ++ packed4 ++ packed5 ++ packed6 ++ packed7

def digit64 (c : Nat) : Nat :=
  if 65≤c ∧ c≤90 then c-65
  else if 97≤c ∧ c≤122 then c-97+26
  else if 48≤c ∧ c≤57 then c-48+52
  else if c=43 then 62 else 63

def decode64 (s : String) : Array Nat := Id.run do
  let mut a : Array Nat := #[]
  let mut x := 0
  let mut n := 0
  for c in s.toList do
    if c != '=' then
      x := 64*x+digit64 c.toNat
      n := n+6
      if n≥8 then
        n := n-8
        a := a.push (x / 2^n)
        x := x % 2^n
  return a

def decompress (a : Array Nat) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  let mut i := 0
  for _ in List.range a.size do
    if i≥a.size then break
    let tag := a.getD i 0
    i := i+1
    if tag<128 then
      for _ in List.range tag do
        out := out.push (a.getD i 0)
        i := i+1
    else
      let d := 256*a.getD i 0+a.getD (i+1) 0
      i := i+2
      for _ in List.range (tag-128+4) do
        out := out.push (out.getD (out.size-d) 0)
  return out

def raw : Array Nat := decompress (decode64 payload)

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

def parseTerm (xs : List Nat) : Term 6 :=
  let e := number (xs.take 3)
  (fun i => e/8^i.val%8,(signed (number (xs.drop 3)) : Rat))

def parsePoly (xs : List Nat) : Poly :=
  ((split 46 xs).filter (fun s => !s.isEmpty)).map parseTerm

def dictionary : Array Poly :=
  Array.ofFn (fun i : Fin 266 => parsePoly (lines.getD i.val []))

def ids (xs : List Nat) : List Nat :=
  (List.range (xs.length/2)).map fun i => number ((xs.drop (2*i)).take 2)

structure Factored where
  scalar : Rat
  numerator : List Nat
  denominator : List Nat

def parseFraction (xs : List Nat) : Factored :=
  let p := (split 46 xs).toArray
  ⟨(signed (number (p.getD 0 [])) : Rat)/(number (p.getD 1 []) : Rat),
    ids (p.getD 2 []), ids (p.getD 3 [])⟩

def tensorFractions : Array Factored :=
  Array.ofFn (fun i : Fin 512 => parseFraction (lines.getD (267+i.val) []))

def coeffFractions : Array Factored :=
  Array.ofFn (fun i : Fin 198 => parseFraction (lines.getD (780+i.val) []))

def scaleFraction : Factored := parseFraction (lines.getD 979 [])
def clearFraction : Factored := parseFraction (lines.getD 980 [])

def normal (p : Poly) : Poly := collapse (sortTerms p)

def expand (q : Rat) (factors : List Nat) : Poly :=
  if q=0 then [] else
  factors.foldl (fun p i => normal (mul p (dictionary.getD i [])))
    [(fun _ => 0,q)]

def numerator (x : Factored) : Poly := expand x.scalar x.numerator
def denominatorPoly (x : Factored) : Poly := expand 1 x.denominator

def cancel (a b : List Nat) : List Nat := b.foldl List.erase a

def cleared (s x : Factored) : Poly :=
  expand (s.scalar*x.scalar) (cancel (s.numerator++x.numerator) x.denominator)

def valid (s x : Factored) : Bool :=
  s.denominator.isEmpty &&
    x.denominator.all (fun i =>
      decide (x.denominator.count i ≤ (s.numerator++x.numerator).count i))

-- Each closed check is reduced independently by the kernel. Avoid
-- duplicating the full decision reduction in the tactic elaborator.
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem encoded_size : (decode64 payload).size=12263 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem decoded_size : raw.size=32892 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem line_count : lines.size=981 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem dictionary_term_count :
    (dictionary.toList.map List.length).sum=4756 := by
  decide +kernel

theorem data_sizes : (decode64 payload).size=12263 ∧ raw.size=32892 ∧
    lines.size=981 ∧ (dictionary.toList.map List.length).sum=4756 :=
  ⟨encoded_size, decoded_size, line_count, dictionary_term_count⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tensor_clearing_valid :
    ∀ i : Fin 512, valid scaleFraction (tensorFractions.getD i.val ⟨0,[],[]⟩)=true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem coefficient_clearing_valid :
    ∀ i : Fin 198, valid clearFraction (coeffFractions.getD i.val ⟨0,[],[]⟩)=true := by
  decide +kernel

theorem clearing_valid :
    (∀ i : Fin 512, valid scaleFraction (tensorFractions.getD i.val ⟨0,[],[]⟩)=true) ∧
    (∀ i : Fin 198, valid clearFraction (coeffFractions.getD i.val ⟨0,[],[]⟩)=true) :=
  ⟨tensor_clearing_valid, coefficient_clearing_valid⟩

end Brent.Paper2.Archive.ActualTransport
