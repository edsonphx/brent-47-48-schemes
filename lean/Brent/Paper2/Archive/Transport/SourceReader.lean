import Brent.Paper2.Archive.Transport.SourceData

/-! Eliminate table construction from the original polynomial-data lookup.
The parsers, factor lists, and sparse-polynomial operations are unchanged. -/
namespace Brent.Paper2.Archive.ActualTransport.SourceReader
open SparseRat TransportCheck SourceData

def dictionaryAt (read : Nat → List Nat) (i : Nat) : Poly :=
  if i < 266 then parsePoly (read i) else []

def expandAt (read : Nat → List Nat) (q : Rat) (factors : List Nat) : Poly :=
  if q=0 then [] else
  factors.foldl (fun p i => normal (mul p (dictionaryAt read i)))
    [(fun _ => 0,q)]

def numeratorAt (read : Nat → List Nat) (x : Factored) : Poly :=
  expandAt read x.scalar x.numerator

def denominatorAt (read : Nat → List Nat) (x : Factored) : Poly :=
  expandAt read 1 x.denominator

def clearedAt (read : Nat → List Nat) (s x : Factored) : Poly :=
  expandAt read (s.scalar*x.scalar) (cancel (s.numerator++x.numerator) x.denominator)

def scaleAt (read : Nat → List Nat) : Factored := parseFraction (read 979)
def commonDenAt (read : Nat → List Nat) : Factored := parseFraction (read 980)

def tensorAt (read : Nat → List Nat) (e : Equation) : Factored :=
  parseFraction (read (267+(encode e).val))

def coefficientAt (read : Nat → List Nat) (i : Idx) : Factored :=
  parseFraction (read (780+i.val))

def fromReader (read : Nat → List Nat) : Data where
  scale := numeratorAt read (scaleAt read)
  commonDen := numeratorAt read (commonDenAt read)
  tensorNum e := numeratorAt read (tensorAt read e)
  tensorDen e := denominatorAt read (tensorAt read e)
  scaled e := clearedAt read (scaleAt read) (tensorAt read e)
  coefficientNum i := numeratorAt read (coefficientAt read i)
  coefficientDen i := denominatorAt read (coefficientAt read i)
  cleared i := clearedAt read (commonDenAt read) (coefficientAt read i)

private theorem ofFn_getD_nat {α : Type} {n : Nat} (f : Fin n → α)
    (i : Nat) (fallback : α) :
    (Array.ofFn f).getD i fallback = if h : i < n then f ⟨i,h⟩ else fallback := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  split <;> rfl

theorem dictionaryFrom_lookup (text : Array (List Nat)) (i : Nat) :
    (dictionaryFrom text).getD i [] = dictionaryAt (fun j => text.getD j []) i := by
  unfold dictionaryFrom
  rw [ofFn_getD_nat]
  by_cases hi : i < 266
  · simp only [dif_pos hi, dictionaryAt, if_pos hi]
  · simp only [dif_neg hi, dictionaryAt, if_neg hi]

theorem expandFrom_reader (text : Array (List Nat)) (q : Rat) (factors : List Nat) :
    expandFrom text q factors = expandAt (fun j => text.getD j []) q factors := by
  simp only [expandFrom, expandAt, dictionaryFrom_lookup]

theorem tensorFrom_reader (text : Array (List Nat)) (e : Equation) :
    tensorFrom text e = tensorAt (fun j => text.getD j []) e := by
  unfold tensorFrom
  rw [ofFn_getD_nat, dif_pos (encode e).isLt]
  rfl

theorem coefficientFrom_reader (text : Array (List Nat)) (i : Idx) :
    coefficientFrom text i = coefficientAt (fun j => text.getD j []) i := by
  unfold coefficientFrom
  rw [ofFn_getD_nat, dif_pos i.isLt]
  rfl

theorem fromLines_reader (text : Array (List Nat)) :
    fromLines text = fromReader (fun i => text.getD i []) := by
  simp only [fromLines, fromReader, numeratorFrom, numeratorAt,
    denominatorFrom, denominatorAt, clearedFrom, clearedAt, expandFrom_reader,
    tensorFrom_reader, coefficientFrom_reader, scaleFrom, scaleAt,
    commonDenFrom, commonDenAt]

private theorem array_getD {α : Type} (xs : List α) (i : Nat) (fallback : α) :
    xs.toArray.getD i fallback = xs.getD i fallback := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD]

theorem fromList_reader (text : List (List Nat)) :
    fromLines text.toArray = fromReader (fun i => text.getD i []) :=
  (fromLines_reader text.toArray).trans
    (congrArg fromReader (funext (fun i => array_getD text i [])))

theorem actual_eq_reader :
    actual = fromReader (fun i => TransportLineData.lineList.getD i []) :=
  actual_eq_source.trans (fromList_reader TransportLineData.lineList)

end Brent.Paper2.Archive.ActualTransport.SourceReader
