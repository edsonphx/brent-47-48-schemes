import Brent.Paper2.Archive.Ambient.MarkedChart
import Brent.Paper2.PackedTrace

/-! Actual marked source differential. The first 141 rows are
the independently selected sparse-catalogue symmetries, the next
six are the uncompensated line derivatives, and the last 352
are the free anchored core coordinates. -/
namespace Brent.Paper2.Archive.AmbientChart.Differential
open SparseRat TransportCheck Brent.PackedRank
open scoped BigOperators

def fractionDerivative (n d : Poly) (j : Fin 6) : Rat :=
  (mark (derivative j n)*mark d-mark n*mark (derivative j d))/(mark d)^2

def outerDerivative (q : Fin 32) (m : Fin 3) (i : Fin 16) (j : Fin 6) : Rat :=
  fractionDerivative (outer q m i) (outDen m) j

def embDerivative (m : Fin 3) (i : Fin 16) (k : Fin 8) (j : Fin 6) : Rat :=
  fractionDerivative (emb m i k) (embDen m) j

def lineDerivative (j : Fin 6) (s : Fin 48) (m : Fin 3) (i : Fin 16) : Rat :=
  match coreAt s with
  | some q => ∑ k : Fin 8, embDerivative m i k j * coreMark q m k
  | none => outerDerivative (exteriorAt s) m i j

def anchor (q : Fin 16) (m : Fin 3) : Fin 8 :=
  ((List.ofFn fun i : Fin 8 => i).find? (fun i => coreMark q m i≠0)).getD 0

def freeSlots : Array (Fin 16 × Fin 3 × Fin 8) :=
  ((List.ofFn fun q : Fin 16 => q).flatMap fun q =>
    (List.ofFn fun m : Fin 3 => m).flatMap fun m =>
      ((List.ofFn fun i : Fin 8 => i).filter fun i =>
        m=2 ∨ i≠anchor q m).map fun i => (q,m,i)).toArray

def freeSlot (j : Fin 352) : Fin 16 × Fin 3 × Fin 8 :=
  freeSlots.getD j.val (0,0,0)

theorem free_count : freeSlots.size=352 := by decide
theorem anchor_units : ∀ q : Fin 16, ∀ m : Fin 3, coreMark q m (anchor q m)≠0 := by decide
theorem free_injective : Function.Injective freeSlot := by decide

def coreDerivative (j : Fin 352) (s : Fin 48) (m : Fin 3) (i : Fin 16) : Rat :=
  let (q,n,k) := freeSlot j
  if s=coreLabels q ∧ m=n then vMark m i k else 0

def symIndex (j : Fin 141) : Nat :=
  if j.val<111 then j.val else if j.val<126 then j.val+1 else j.val+2

def factorAt (s : Fin 48) (m : Fin 3) (a b : Nat) : Rat :=
  sparseMark s m (Fin.ofNat 16 (4*a+b))

def symDerivative (j : Fin 141) (s : Fin 48) (m : Fin 3) (k : Fin 16) : Rat :=
  let n := symIndex j
  let a := k.val/4
  let b := k.val%4
  if n<96 then
    if s.val=n/2 then
      if m=0 then sparseMark s m k
      else if m.val=n%2+1 then -sparseMark s m k else 0
    else 0
  else
    let g := (n-96)/16
    let x := (n-96)/4%4
    let y := (n-96)%4
    if g=0 then
      if m=0 ∧ a=y then factorAt s 0 x b
      else if m=2 ∧ a=x then -factorAt s 2 y b else 0
    else if g=1 then
      if m=0 ∧ b=x then -factorAt s 0 a y
      else if m=1 ∧ a=y then factorAt s 1 x b else 0
    else
      if m=1 ∧ b=x then -factorAt s 1 a y
      else if m=2 ∧ b=y then factorAt s 2 a x else 0

def sourceEntry (j : Fin 499) (k : Fin 2304) : Rat :=
  let s := Fin.ofNat 48 (k.val/48)
  let m := Fin.ofNat 3 (k.val/16)
  let i := Fin.ofNat 16 k.val
  if j.val<141 then symDerivative (Fin.ofNat 141 j.val) s m i
  else if j.val<147 then lineDerivative (Fin.ofNat 6 (j.val-141)) s m i
  else coreDerivative (Fin.ofNat 352 (j.val-147)) s m i

/-- All actual marked entries are integers. Their denominator-one
certificate is checked separately before characteristic-zero transfer. -/
def red (x : Rat) : Int := x.num

def sourceRow (j : Fin 499) : Brent.SparseRow.Row :=
  Brent.SparseRow.ofIndexed fun k : Fin 2304 => (k.val,red (sourceEntry j k))

def sourceTrace : Trace 499 2304 499 := build 3 sourceRow

end Brent.Paper2.Archive.AmbientChart.Differential
