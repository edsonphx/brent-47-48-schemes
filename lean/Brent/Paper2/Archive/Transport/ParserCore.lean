import Brent.Paper2.Archive.TransportCheck
import Brent.Paper2.Archive.Transport.TextCore

/-! The original rational factor-data parser. Its definitions retain their
names and bodies from `Transport.Decode`; text parsing is reexported. -/

namespace Brent.Paper2.Archive.ActualTransport
open SparseRat TransportCheck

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

end Brent.Paper2.Archive.ActualTransport
