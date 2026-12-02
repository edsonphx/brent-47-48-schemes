import Brent.Paper2.Archive.StructuralMergeSort
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ext

/-! An exact rational sparse-polynomial checker for the original archive.
Sorting is used only for speed. Soundness follows from permutation and
from merging literally equal exponent vectors. The key need not be
injective for soundness; no finite-field zero test or sampling is used. -/
namespace Brent.Paper2.Archive.SparseRat
open scoped BigOperators
abbrev Exponent (n : Nat) := Fin n → Nat
abbrev Term (n : Nat) := Exponent n × Rat
abbrev Sparse (n : Nat) := List (Term n)
abbrev P (n : Nat) := MvPolynomial (Fin n) Rat

noncomputable def ex {n : Nat} (a : Exponent n) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm a

noncomputable def mono {n : Nat} (t : Term n) : P n :=
  MvPolynomial.monomial (ex t.1) t.2

noncomputable def denote {n : Nat} (a : Sparse n) : P n :=
  (a.map mono).sum

@[simp] theorem denote_nil {n : Nat} : denote ([] : Sparse n)=0 := rfl
@[simp] theorem denote_cons {n : Nat} (t : Term n) (p : Sparse n) :
    denote (t::p)=mono t+denote p := rfl

@[simp] theorem denote_append {n : Nat} (a b : Sparse n) :
    denote (a++b)=denote a+denote b := by
  simp [denote,List.map_append,List.sum_append]

def neg {n : Nat} (a : Sparse n) : Sparse n := a.map fun t => (t.1,-t.2)

@[simp] theorem denote_neg {n : Nat} (a : Sparse n) :
    denote (neg a)=-denote a := by
  induction a with
  | nil => simp [neg]
  | cons t a ih =>
    simp only [neg,List.map_cons,denote_cons]
    change mono (t.1,-t.2)+denote (neg a)=_
    rw [ih]
    simp only [mono,map_neg]
    abel

def mulTerm {n : Nat} (a b : Term n) : Term n :=
  (fun i => a.1 i+b.1 i,a.2*b.2)
def mul {n : Nat} (a b : Sparse n) : Sparse n :=
  a.flatMap fun t => b.map (mulTerm t)

theorem ex_add {n : Nat} (a b : Exponent n) :
    ex (fun i => a i+b i)=ex a+ex b := by
  ext i
  simp [ex]

theorem mono_mul {n : Nat} (a b : Term n) :
    mono (mulTerm a b)=mono a*mono b := by
  simp [mono,mulTerm,MvPolynomial.monomial_mul,ex_add]

theorem denote_mulTerm {n : Nat} (a : Term n) (b : Sparse n) :
    denote (b.map (mulTerm a))=mono a*denote b := by
  induction b with
  | nil => simp
  | cons t b ih => simp only [List.map_cons,denote_cons,mono_mul,ih,mul_add]

@[simp] theorem denote_mul {n : Nat} (a b : Sparse n) :
    denote (mul a b)=denote a*denote b := by
  induction a with
  | nil => simp [mul]
  | cons t a ih =>
    change denote (b.map (mulTerm t)++mul a b)=_
    rw [denote_append,denote_mulTerm,ih,denote_cons,add_mul]

def dTerm {n : Nat} (i : Fin n) (t : Term n) : Term n :=
  (fun j => if j=i then t.1 j-1 else t.1 j,t.2*(t.1 i : Rat))

def derivative {n : Nat} (i : Fin n) (a : Sparse n) : Sparse n :=
  a.map (dTerm i)

theorem mono_derivative {n : Nat} (i : Fin n) (t : Term n) :
    mono (dTerm i t)=MvPolynomial.pderiv i (mono t) := by
  have he : ex (dTerm i t).1=ex t.1-Finsupp.single i 1 := by
    ext j
    by_cases h : j=i <;> simp [ex,dTerm,h]
  change MvPolynomial.monomial (ex (dTerm i t).1) (dTerm i t).2 =
    MvPolynomial.pderiv i (MvPolynomial.monomial (ex t.1) t.2)
  rw [he,MvPolynomial.pderiv_monomial]
  simp [dTerm,ex]

@[simp] theorem denote_derivative {n : Nat} (i : Fin n) (a : Sparse n) :
    denote (derivative i a)=MvPolynomial.pderiv i (denote a) := by
  induction a with
  | nil => simp [derivative]
  | cons t a ih =>
    change mono (dTerm i t)+denote (derivative i a)=_
    rw [mono_derivative,ih,denote_cons,map_add]

def sums {n : Nat} (a : List (Sparse n)) : Sparse n := a.flatten

theorem denote_sums {n : Nat} (a : List (Sparse n)) :
    denote (sums a)=(a.map denote).sum := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change denote (x++sums a)=_
    rw [denote_append,ih]
    rfl

def sumFin {n m : Nat} (a : Fin m → Sparse n) : Sparse n := sums (List.ofFn a)

theorem denote_sumFin {n m : Nat} (a : Fin m → Sparse n) :
    denote (sumFin a)=∑ i, denote (a i) := by
  rw [sumFin,denote_sums,← List.ofFn_comp',List.sum_ofFn]

def key {n : Nat} (a : Exponent n) : Nat :=
  (List.ofFn fun i : Fin n => a i*64^i.val).sum

def combineHead {n : Nat} (x : Term n) (a : Sparse n) : Sparse n :=
  if x.2=0 then a else
  match a with
  | [] => [x]
  | y::ys =>
    if x.1=y.1 then
      let c := x.2+y.2
      if c=0 then ys else (x.1,c)::ys
    else x::y::ys

theorem denote_combineHead {n : Nat} (x : Term n) (a : Sparse n) :
    denote (combineHead x a)=mono x+denote a := by
  by_cases hx : x.2=0
  · simp [combineHead,hx,mono]
  · cases a with
    | nil => simp [combineHead,hx]
    | cons y ys =>
      by_cases he : x.1=y.1
      · by_cases hc : x.2+y.2=0
        · simp only [combineHead,if_neg hx,if_pos he,if_pos hc,denote_cons]
          have hz : mono x+mono y=0 := by
            simp only [mono,← he,← map_add,hc,map_zero]
          rw [← add_assoc,hz,zero_add]
        · simp only [combineHead,if_neg hx,if_pos he,if_neg hc,denote_cons]
          simp only [mono,map_add,← he,add_assoc]
      · simp [combineHead,hx,he]

def sortTerms {n : Nat} (a : Sparse n) : Sparse n :=
  StructuralMergeSort.sort a (fun x y => decide (key x.1≤key y.1))

/-- Preserve the original stable ordering exactly while making its
closed evaluations available to kernel reduction. -/
theorem sortTerms_eq_mergeSort {n : Nat} (a : Sparse n) :
    sortTerms a=a.mergeSort (fun x y => decide (key x.1≤key y.1)) :=
  StructuralMergeSort.sort_eq_mergeSort a _

theorem denote_sortTerms {n : Nat} (a : Sparse n) :
    denote (sortTerms a)=denote a := by
  unfold denote sortTerms
  rw [StructuralMergeSort.sort_eq_mergeSort]
  exact ((List.mergeSort_perm a (fun x y => decide (key x.1≤key y.1))).map mono).sum_eq

def collapse {n : Nat} (a : Sparse n) : Sparse n := a.foldr combineHead []

theorem denote_collapse {n : Nat} (a : Sparse n) :
    denote (collapse a)=denote a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change denote (combineHead x (collapse a))=_
    rw [denote_combineHead,ih,denote_cons]

def check {n : Nat} (a : Sparse n) : Bool := (collapse (sortTerms a)).isEmpty

theorem zero_of_check {n : Nat} (a : Sparse n) (h : check a=true) :
    denote a=0 := by
  have hnil : collapse (sortTerms a)=[] := by simpa [check] using h
  rw [← denote_sortTerms a,← denote_collapse (sortTerms a),hnil,denote_nil]

def mark {n : Nat} (a : Sparse n) : Rat := (a.map Prod.snd).sum

theorem eval_mark {n : Nat} (a : Sparse n) :
    MvPolynomial.eval (fun _ : Fin n => (1 : Rat)) (denote a)=mark a := by
  induction a with
  | nil => simp [mark]
  | cons x a ih =>
    rw [denote_cons,map_add,ih]
    simp [mono,mark,MvPolynomial.eval_monomial]

end Brent.Paper2.Archive.SparseRat
