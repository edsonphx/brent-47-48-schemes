import Brent.Paper2.Archive.SparsePullback
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Exact cleared polynomial arithmetic for the moving ambient chart.
Every computation is interpreted in the original six-variable rational
polynomial ring by the existing sparse checker. -/
namespace Brent.Paper2.Archive.AmbientChart
open SparseRat SparsePullback TransportCheck
open scoped BigOperators
abbrev S := Poly

def c (q : Rat) : S := if q=0 then [] else scalar q
def t (i : Fin 6) : S := [(fun j => if i=j then 1 else 0,1)]
def addP (a b : S) : S := normal (a++b)
def subP (a b : S) : S := normal (a++neg b)

scoped instance : OfNat S n := ⟨c n⟩
scoped instance : Add S := ⟨addP⟩
scoped instance : Sub S := ⟨subP⟩
scoped instance : Neg S := ⟨neg⟩
scoped instance : Mul S := ⟨mulN⟩
scoped instance : Pow S Nat := ⟨power⟩

@[simp] theorem denote_c (q : Rat) : denote (c q)=MvPolynomial.C q := by
  by_cases h : q=0 <;> simp [c,h]
@[simp] theorem denote_add (a b : S) : denote (a+b)=denote a+denote b := by
  simp [HAdd.hAdd,Add.add,addP]
@[simp] theorem denote_sub (a b : S) : denote (a-b)=denote a-denote b := by
  change denote (normal (a++neg b))=denote a-denote b
  simp only [denote_normal,denote_append,denote_neg,sub_eq_add_neg]
@[simp] theorem denote_negP (a : S) : denote (-a)=-denote a := SparseRat.denote_neg a
@[simp] theorem denote_mulP (a b : S) : denote (a*b)=denote a*denote b :=
  denote_mulN a b
@[simp] theorem denote_powP (a : S) (n : Nat) : denote (a^n)=denote a^n :=
  denote_power a n
@[simp] theorem denote_nat (n : Nat) : denote (OfNat.ofNat n : S)=MvPolynomial.C (n : Rat) :=
  denote_c n

def eqCheck (a b : S) : Bool := check (a-b)
theorem eq_of_check (a b : S) (h : eqCheck a b=true) : denote a=denote b := by
  have hz := zero_of_check _ h
  rw [denote_sub] at hz
  exact sub_eq_zero.mp hz

end Brent.Paper2.Archive.AmbientChart
