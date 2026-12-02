import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

/-! A small exact polynomial-certificate kernel. Coefficients are arbitrary
integers and exponents are finite-support functions. No zero test modulo a
prime is used to establish an identity over Q. A fast generator may supply
the normal forms, but the semantics are checked by the kernel. -/
namespace Brent.Paper2.PolyCertificate

abbrev Term (σ : Type*) := (σ →₀ Nat) × Int
abbrev Sparse (σ : Type*) := List (Term σ)

noncomputable def denote {σ : Type*} (p : Sparse σ) : MvPolynomial σ Int :=
  (p.map fun t => MvPolynomial.monomial t.1 t.2).sum

theorem denote_nil {σ : Type*} : denote ([] : Sparse σ) = 0 := rfl

theorem denote_cons {σ : Type*} (t : Term σ) (p : Sparse σ) :
    denote (t::p) = MvPolynomial.monomial t.1 t.2+denote p := rfl

theorem denote_append {σ : Type*} (p q : Sparse σ) :
    denote (p++q) = denote p+denote q := by
  simp [denote,List.map_append,List.sum_append]

def neg {σ : Type*} (p : Sparse σ) : Sparse σ :=
  p.map fun (m,c) => (m,-c)

theorem denote_neg {σ : Type*} (p : Sparse σ) :
    denote (neg p) = -denote p := by
  induction p with
  | nil => simp [neg,denote]
  | cons t p ih =>
    rcases t with ⟨m,c⟩
    simp only [neg,List.map_cons,denote_cons]
    change MvPolynomial.monomial m (-c)+denote (neg p) =
      -(MvPolynomial.monomial m c+denote p)
    rw [map_neg,ih]
    ring

noncomputable def mulTerm {σ : Type*} [DecidableEq σ] (x y : Term σ) : Term σ :=
  (x.1+y.1,x.2*y.2)

noncomputable def mul {σ : Type*} [DecidableEq σ] (p q : Sparse σ) : Sparse σ :=
  p.flatMap fun x => q.map (mulTerm x)

theorem denote_mulTerm {σ : Type*} [DecidableEq σ] (x : Term σ) (q : Sparse σ) :
    denote (q.map (mulTerm x)) = MvPolynomial.monomial x.1 x.2 * denote q := by
  induction q with
  | nil => simp [denote]
  | cons y q ih =>
    simp only [List.map_cons,denote_cons,mulTerm]
    rw [ih,mul_add,MvPolynomial.monomial_mul]

theorem denote_mul {σ : Type*} [DecidableEq σ] (p q : Sparse σ) :
    denote (mul p q) = denote p*denote q := by
  induction p with
  | nil => simp [mul,denote]
  | cons x p ih =>
    simp only [mul,List.flatMap_cons]
    change denote (q.map (mulTerm x)++mul p q) = _
    rw [denote_append,denote_mulTerm,ih,denote_cons,add_mul]

/-- Inserting a term combines only equal exponents. Soundness does not rely
on sortedness, a degree bound, or uniqueness of the resulting representation. -/
def insert {σ : Type*} [DecidableEq σ] (x : Term σ) : Sparse σ → Sparse σ
  | [] => if x.2 = 0 then [] else [x]
  | y::ys =>
    if x.1 = y.1 then
      let c := x.2+y.2
      if c = 0 then ys else (x.1,c)::ys
    else y::insert x ys

theorem denote_insert {σ : Type*} [DecidableEq σ] (x : Term σ) (p : Sparse σ) :
    denote (insert x p) = MvPolynomial.monomial x.1 x.2+denote p := by
  induction p with
  | nil =>
    by_cases h : x.2=0 <;> simp [insert,h,denote]
  | cons y ys ih =>
    by_cases h : x.1=y.1
    · by_cases hc : x.2+y.2=0
      · simp only [insert,if_pos h,if_pos hc,denote_cons]
        rw [← h]
        have hz : MvPolynomial.monomial x.1 x.2+MvPolynomial.monomial x.1 y.2 = 0 := by
          rw [← map_add,hc,map_zero]
        rw [← add_assoc,hz,zero_add]
      · simp only [insert,if_pos h,if_neg hc,denote_cons]
        rw [map_add,← h,add_assoc]
    · simp only [insert,if_neg h,denote_cons,ih]
      abel

def normal {σ : Type*} [DecidableEq σ] : Sparse σ → Sparse σ
  | [] => []
  | x::xs => insert x (normal xs)

theorem denote_normal {σ : Type*} [DecidableEq σ] (p : Sparse σ) :
    denote (normal p) = denote p := by
  induction p with
  | nil => rfl
  | cons x xs ih => rw [normal,denote_insert,ih,denote_cons]

def checkZero {σ : Type*} [DecidableEq σ] (p : Sparse σ) : Bool :=
  (normal p).isEmpty

theorem zero_of_checkZero {σ : Type*} [DecidableEq σ] (p : Sparse σ)
    (h : checkZero p = true) : denote p = 0 := by
  rw [← denote_normal p]
  have hn : normal p = [] := by simpa [checkZero] using h
  rw [hn,denote_nil]

theorem equality_of_checked_difference {σ : Type*} [DecidableEq σ] (p q : Sparse σ)
    (h : checkZero (p++neg q) = true) : denote p = denote q := by
  have hz := zero_of_checkZero _ h
  rw [denote_append,denote_neg,← sub_eq_add_neg] at hz
  exact sub_eq_zero.mp hz

/-- Exact divisibility is an identity with an explicit quotient; zero of a
modular remainder is never sufficient. -/
theorem quotient_of_check {σ : Type*} [DecidableEq σ] (a b q : Sparse σ)
    (h : checkZero (a++neg (mul b q)) = true) :
    denote a = denote b*denote q := by
  rw [← denote_mul]
  exact equality_of_checked_difference _ _ h

end Brent.Paper2.PolyCertificate
