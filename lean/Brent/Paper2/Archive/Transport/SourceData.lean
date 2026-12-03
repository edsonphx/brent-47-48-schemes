import Brent.Paper2.Archive.Transport.Data

/-! Rebind the original rational-polynomial data to the certified original text.
Every sparse operation and every parser is reused unchanged. -/
namespace Brent.Paper2.Archive.ActualTransport.SourceData
open SparseRat TransportCheck

def dictionaryFrom (text : Array (List Nat)) : Array Poly :=
  Array.ofFn (fun i : Fin 266 => parsePoly (text.getD i.val []))

def expandFrom (text : Array (List Nat)) (q : Rat) (factors : List Nat) : Poly :=
  if q=0 then [] else
  factors.foldl (fun p i => normal (mul p ((dictionaryFrom text).getD i [])))
    [(fun _ => 0,q)]

def numeratorFrom (text : Array (List Nat)) (x : Factored) : Poly :=
  expandFrom text x.scalar x.numerator

def denominatorFrom (text : Array (List Nat)) (x : Factored) : Poly :=
  expandFrom text 1 x.denominator

def clearedFrom (text : Array (List Nat)) (s x : Factored) : Poly :=
  expandFrom text (s.scalar*x.scalar) (cancel (s.numerator++x.numerator) x.denominator)

def scaleFrom (text : Array (List Nat)) : Factored := parseFraction (text.getD 979 [])
def commonDenFrom (text : Array (List Nat)) : Factored := parseFraction (text.getD 980 [])

def tensorFrom (text : Array (List Nat)) (e : Equation) : Factored :=
  (Array.ofFn (fun i : Fin 512 => parseFraction (text.getD (267+i.val) []))).getD
    (encode e).val ⟨0,[],[]⟩

def coefficientFrom (text : Array (List Nat)) (i : Idx) : Factored :=
  (Array.ofFn (fun j : Fin 198 => parseFraction (text.getD (780+j.val) []))).getD
    i.val ⟨0,[],[]⟩

def fromLines (text : Array (List Nat)) : Data where
  scale := numeratorFrom text (scaleFrom text)
  commonDen := numeratorFrom text (commonDenFrom text)
  tensorNum e := numeratorFrom text (tensorFrom text e)
  tensorDen e := denominatorFrom text (tensorFrom text e)
  scaled e := clearedFrom text (scaleFrom text) (tensorFrom text e)
  coefficientNum i := numeratorFrom text (coefficientFrom text i)
  coefficientDen i := denominatorFrom text (coefficientFrom text i)
  cleared i := clearedFrom text (commonDenFrom text) (coefficientFrom text i)

private theorem expandFrom_original (q : Rat) (factors : List Nat) :
    expandFrom lines q factors = expand q factors := rfl

private theorem numeratorFrom_original (x : Factored) :
    numeratorFrom lines x = numerator x := expandFrom_original _ _

private theorem denominatorFrom_original (x : Factored) :
    denominatorFrom lines x = denominatorPoly x := expandFrom_original _ _

private theorem clearedFrom_original (s x : Factored) :
    clearedFrom lines s x = cleared s x := expandFrom_original _ _

private theorem scaleFrom_original : scaleFrom lines = scaleFraction := rfl
private theorem commonDenFrom_original : commonDenFrom lines = clearFraction := rfl
private theorem tensorFrom_original (e : Equation) : tensorFrom lines e = tfrac e := rfl
private theorem coefficientFrom_original (i : Idx) : coefficientFrom lines i = cfrac i := rfl

theorem fromLines_original : fromLines lines = actual := by
  simp only [fromLines, actual, numeratorFrom_original, denominatorFrom_original,
    clearedFrom_original, scaleFrom_original, commonDenFrom_original,
    tensorFrom_original, coefficientFrom_original]

theorem actual_eq_source : actual = fromLines TransportLineData.lineList.toArray :=
  fromLines_original.symm.trans (congrArg fromLines TransportTextCertificate.lines_eq)

end Brent.Paper2.Archive.ActualTransport.SourceData
