import Brent.Paper2.Nonlinear.DonorPackedDag

/-! Exact bivariate source-coordinate compilation. Only the physical
coefficients are sent to the packed integer verifier. The two frame
variables are retained formally; there is no interpolation grid. -/

namespace Brent.Paper2.Nonlinear.DonorPackedFrame
open Brent.Paper2.Archive
open DonorPackedTree (Tree)
open SparseExpression (Expression)

structure FrameTerm where
  s : Nat
  r : Nat
  coeff : Tree

abbrev Frame := List FrameTerm

def evaluateTerm {R : Type*} [CommRing R] (x : Fin 6 → R) (t : FrameTerm) : R :=
  DonorPackedTree.evaluate x t.coeff * x 4 ^ t.s * x 5 ^ t.r

def evaluate {R : Type*} [CommRing R] (x : Fin 6 → R) (p : Frame) : R :=
  (p.map (evaluateTerm x)).sum

@[simp] theorem evaluate_nil {R : Type*} [CommRing R] (x : Fin 6 → R) :
    evaluate x [] = 0 := rfl

@[simp] theorem evaluate_cons {R : Type*} [CommRing R] (x : Fin 6 → R)
    (t : FrameTerm) (p : Frame) :
    evaluate x (t::p) = evaluateTerm x t + evaluate x p := rfl

theorem evaluate_append {R : Type*} [CommRing R] (x : Fin 6 → R)
    (a b : Frame) : evaluate x (a++b)=evaluate x a+evaluate x b := by
  simp [evaluate,List.map_append,List.sum_append]

/-- A zero certificate is dropped only if the exact sparse leaf is empty. -/
def insert (t : FrameTerm) : Frame → Frame
  | [] => if DonorPackedTree.isZero t.coeff then [] else [t]
  | u::us =>
    if DonorPackedTree.isZero t.coeff then u::us
    else if t.s=u.s ∧ t.r=u.r then
      let c := DonorPackedTree.addReduced t.coeff u.coeff
      if DonorPackedTree.isZero c then us else ⟨u.s,u.r,c⟩::us
    else u::insert t us

theorem evaluate_insert {R : Type*} [CommRing R] (x : Fin 6 → R)
    (t : FrameTerm) (p : Frame) :
    evaluate x (insert t p)=evaluateTerm x t+evaluate x p := by
  induction p with
  | nil =>
    simp only [insert]
    split
    · have h := DonorPackedTree.evaluate_zero_of_isZero x t.coeff ‹_›
      simp [evaluateTerm,h]
    · simp
  | cons u us ih =>
    simp only [insert]
    split
    · have h := DonorPackedTree.evaluate_zero_of_isZero x t.coeff ‹_›
      simp [evaluateTerm,h]
    · split
      · rename_i he
        rcases he with ⟨hs,hr⟩
        split
        · rename_i hz
          have h := DonorPackedTree.evaluate_zero_of_isZero x
            (DonorPackedTree.addReduced t.coeff u.coeff) hz
          rw [DonorPackedTree.evaluate_addReduced] at h
          simp only [evaluate_cons,evaluateTerm,hs,hr]
          rw [← add_assoc,← add_mul,← add_mul,h,zero_mul,zero_mul,zero_add]
        · simp only [evaluate_cons,evaluateTerm,hs,hr,DonorPackedTree.evaluate_addReduced]
          ring
      · simp only [evaluate_cons,ih]
        abel

def add (a b : Frame) : Frame := a.foldr insert b

theorem evaluate_add {R : Type*} [CommRing R] (x : Fin 6 → R)
    (a b : Frame) : evaluate x (add a b)=evaluate x a+evaluate x b := by
  induction a with
  | nil => simp [add]
  | cons t a ih =>
    change evaluate x (insert t (add a b))=_
    rw [evaluate_insert,ih,evaluate_cons,add_assoc]

def negateTerm (t : FrameTerm) : FrameTerm :=
  {t with coeff:=DonorPackedTree.subReduced DonorPackedTree.zero t.coeff}

def neg (a : Frame) : Frame := a.map negateTerm

theorem evaluate_neg {R : Type*} [CommRing R] (x : Fin 6 → R) (a : Frame) :
    evaluate x (neg a) = -evaluate x a := by
  induction a with
  | nil => simp [neg]
  | cons t a ih =>
    change evaluateTerm x (negateTerm t)+evaluate x (neg a)=_
    rw [ih,evaluate_cons]
    simp only [negateTerm,evaluateTerm,DonorPackedTree.evaluate_subReduced,
      DonorPackedTree.zero,DonorPackedTree.evaluate,DonorSparseInteger.denote_nil]
    ring

def mulTerm (a b : FrameTerm) : FrameTerm :=
  ⟨a.s+b.s,a.r+b.r,DonorPackedTree.mulReduced a.coeff b.coeff⟩

theorem evaluate_mulTerm {R : Type*} [CommRing R] (x : Fin 6 → R)
    (a b : FrameTerm) :
    evaluateTerm x (mulTerm a b)=evaluateTerm x a*evaluateTerm x b := by
  simp only [mulTerm,evaluateTerm,DonorPackedTree.evaluate_mulReduced,pow_add]
  ring

def products (t : FrameTerm) (b : Frame) : Frame :=
  (b.map (mulTerm t)).foldr insert []

theorem evaluate_products {R : Type*} [CommRing R] (x : Fin 6 → R)
    (t : FrameTerm) (b : Frame) :
    evaluate x (products t b)=evaluateTerm x t*evaluate x b := by
  induction b with
  | nil => simp [products]
  | cons u b ih =>
    change evaluate x (insert (mulTerm t u) (products t b))=_
    rw [evaluate_insert,evaluate_mulTerm,ih,evaluate_cons,mul_add]

def mul (a b : Frame) : Frame :=
  a.foldr (fun t rest => add (products t b) rest) []

theorem evaluate_mul {R : Type*} [CommRing R] (x : Fin 6 → R) (a b : Frame) :
    evaluate x (mul a b)=evaluate x a*evaluate x b := by
  induction a with
  | nil => simp [mul]
  | cons t a ih =>
    change evaluate x (add (products t b) (mul a b))=_
    rw [evaluate_add,evaluate_products,ih,evaluate_cons,add_mul]

def constant (n : Nat) : Frame :=
  if n=0 then [] else [⟨0,0,DonorPackedTree.natural n⟩]

def atom (i : Fin 6) : Frame :=
  if i=4 then [⟨1,0,DonorPackedTree.one⟩]
  else if i=5 then [⟨0,1,DonorPackedTree.one⟩]
  else [⟨0,0,DonorPackedTree.atom i⟩]

theorem evaluate_constant {R : Type*} [CommRing R] (x : Fin 6 → R) (n : Nat) :
    evaluate x (constant n)=(n:R) := by
  unfold constant
  split
  · simp_all
  · simp [evaluateTerm,DonorPackedTree.natural,DonorPackedTree.evaluate,
      DonorSparseInteger.denote_natural]

theorem evaluate_atom {R : Type*} [CommRing R] (x : Fin 6 → R) (i : Fin 6) :
    evaluate x (atom i)=x i := by
  unfold atom
  split
  · rename_i h
    subst i
    simp [evaluateTerm,DonorPackedTree.one,DonorPackedTree.evaluate,
      DonorSparseInteger.denote_natural]
  · split
    · rename_i h
      subst i
      simp [evaluateTerm,DonorPackedTree.one,DonorPackedTree.evaluate,
        DonorSparseInteger.denote_natural]
    · simp [evaluateTerm,DonorPackedTree.atom,DonorPackedTree.evaluate,
        DonorSparseInteger.denote_atom]

def power (p : Frame) : Nat → Frame
  | 0 => constant 1
  | n+1 => mul (power p n) p

theorem evaluate_power {R : Type*} [CommRing R] (x : Fin 6 → R)
    (p : Frame) (n : Nat) : evaluate x (power p n)=(evaluate x p)^n := by
  induction n with
  | zero => simp [power,evaluate_constant]
  | succ n ih => simp only [power,evaluate_mul,ih,pow_succ]

def compile : Expression 6 → Frame
  | .atom i => atom i
  | .zero => []
  | .one => constant 1
  | .natural n => constant n
  | .add a b => add (compile a) (compile b)
  | .subtract a b => add (compile a) (neg (compile b))
  | .multiply a b => mul (compile a) (compile b)
  | .negate a => neg (compile a)
  | .power a n => power (compile a) n

theorem evaluate_compile {R : Type*} [CommRing R] (x : Fin 6 → R)
    (e : Expression 6) :
    evaluate x (compile e)=SparseExpression.evaluate x e := by
  induction e with
  | atom i => exact evaluate_atom x i
  | zero => rfl
  | one => simpa only [compile,SparseExpression.evaluate,Nat.cast_one] using
      evaluate_constant x 1
  | natural n => exact evaluate_constant x n
  | add a b ha hb => simp only [compile,evaluate_add,ha,hb,SparseExpression.evaluate]
  | subtract a b ha hb => simp only [compile,evaluate_add,evaluate_neg,ha,hb,
      SparseExpression.evaluate,sub_eq_add_neg]
  | multiply a b ha hb => simp only [compile,evaluate_mul,ha,hb,SparseExpression.evaluate]
  | negate a ha => simp only [compile,evaluate_neg,ha,SparseExpression.evaluate]
  | power a n ha => simp only [compile,evaluate_power,ha,SparseExpression.evaluate]

def checkFrame : Frame → Bool
  | [] => true
  | t::ts => DonorPackedContent.check t.coeff && checkFrame ts

theorem evaluate_zero_of_checkFrame {R : Type*} [CommRing R]
    (x : Fin 6 → R) (p : Frame) (h : checkFrame p=true) :
    evaluate x p=0 := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    have hh : DonorPackedContent.check t.coeff=true ∧ checkFrame p=true := by
      simpa [checkFrame,Bool.and_eq_true] using h
    rw [evaluate_cons,ih hh.2]
    simp [evaluateTerm,DonorPackedContent.evaluate_zero_of_check x t.coeff hh.1]

def check (a b : Expression 6) : Bool :=
  checkFrame (compile (.subtract a b))

theorem equal_of_check {R : Type*} [CommRing R] (x : Fin 6 → R)
    (a b : Expression 6) (h : check a b=true) :
    SparseExpression.evaluate x a=SparseExpression.evaluate x b := by
  have hz := evaluate_zero_of_checkFrame x (compile (.subtract a b)) h
  rw [evaluate_compile] at hz
  exact sub_eq_zero.mp hz


/-- Extract and sum *all* terms at the named bidegree. No uniqueness
assumption on the frame representation is needed. Missing slots yield
the exact zero polynomial. -/
def extract (s r : Nat) : Frame → Tree × Frame
  | [] => (DonorPackedTree.zero,[])
  | t::ts =>
    let (c,rest) := extract s r ts
    if t.s=s ∧ t.r=r then (DonorPackedTree.addReduced t.coeff c,rest)
    else (c,t::rest)

theorem evaluate_extract {R : Type*} [CommRing R] (x : Fin 6 → R)
    (s r : Nat) (p : Frame) :
    evaluate x p =
      DonorPackedTree.evaluate x (extract s r p).1*x 4^s*x 5^r +
        evaluate x (extract s r p).2 := by
  induction p with
  | nil =>
    simp [extract,DonorPackedTree.zero,DonorPackedTree.evaluate]
  | cons t p ih =>
    by_cases h : t.s=s ∧ t.r=r
    · rcases h with ⟨hs,hr⟩
      simp only [extract,hs,hr,true_and,if_true,evaluate_cons,
        DonorPackedTree.evaluate_addReduced,evaluateTerm]
      rw [ih]
      ring
    · simp only [extract,if_neg h,evaluate_cons]
      rw [ih]
      abel

/-- Every requested coefficient is checked individually. The complement
is also checked rather than being silently dropped or assumed empty. -/
def checkSlots : List (Nat × Nat) → Frame → Bool
  | [],p => checkFrame p
  | (s,r)::ss,p =>
    let (c,rest) := extract s r p
    DonorPackedContent.check c && checkSlots ss rest

theorem evaluate_zero_of_checkSlots {R : Type*} [CommRing R]
    (x : Fin 6 → R) (ss : List (Nat × Nat)) (p : Frame)
    (h : checkSlots ss p=true) : evaluate x p=0 := by
  induction ss generalizing p with
  | nil => exact evaluate_zero_of_checkFrame x p h
  | cons sr ss ih =>
    rcases sr with ⟨s,r⟩
    have hh : DonorPackedContent.check (extract s r p).1=true ∧
        checkSlots ss (extract s r p).2=true := by
      simpa only [checkSlots,Bool.and_eq_true] using h
    rw [evaluate_extract x s r p,
      DonorPackedContent.evaluate_zero_of_check x _ hh.1,ih _ hh.2]
    simp

/-- Thread the bounded physical-circuit cache through every named
coefficient and the complement. Cache hits never alter the source frame. -/
def checkFrameMemo : Frame → DonorPackedDag.Cache → Bool × DonorPackedDag.Cache
  | [], c => (true, c)
  | t :: ts, c =>
    let a := DonorPackedDag.checkCached t.coeff c
    if a.1 then checkFrameMemo ts a.2 else (false, a.2)

theorem checkFrameMemo_sound (p : Frame) (c : DonorPackedDag.Cache)
    (hc : DonorPackedDag.Valid c) :
    (checkFrameMemo p c).1 = checkFrame p ∧
      DonorPackedDag.Valid (checkFrameMemo p c).2 := by
  induction p generalizing c with
  | nil => exact ⟨rfl, hc⟩
  | cons t p ih =>
    have ha := DonorPackedDag.checkCached_sound t.coeff c hc
    have hb := ih (DonorPackedDag.checkCached t.coeff c).2 ha.2
    simp only [checkFrameMemo, checkFrame]
    split
    · rename_i h
      have ht : DonorPackedContent.check t.coeff = true := ha.1.symm.trans h
      simpa only [ht, Bool.true_and] using hb
    · rename_i h
      have ht : DonorPackedContent.check t.coeff = false := by
        cases he : DonorPackedContent.check t.coeff
        · rfl
        · exact False.elim (h (ha.1.trans he))
      exact ⟨by simp [ht], ha.2⟩

def checkSlotsMemo : List (Nat × Nat) → Frame → DonorPackedDag.Cache →
    Bool × DonorPackedDag.Cache
  | [], p, c => checkFrameMemo p c
  | (s,r) :: ss, p, c =>
    let (t,rest) := extract s r p
    let a := DonorPackedDag.checkCached t c
    if a.1 then checkSlotsMemo ss rest a.2 else (false, a.2)

theorem checkSlotsMemo_sound (ss : List (Nat × Nat)) (p : Frame)
    (c : DonorPackedDag.Cache) (hc : DonorPackedDag.Valid c) :
    (checkSlotsMemo ss p c).1 = checkSlots ss p ∧
      DonorPackedDag.Valid (checkSlotsMemo ss p c).2 := by
  induction ss generalizing p c with
  | nil => exact checkFrameMemo_sound p c hc
  | cons sr ss ih =>
    rcases sr with ⟨s,r⟩
    have ha := DonorPackedDag.checkCached_sound (extract s r p).1 c hc
    have hb := ih (extract s r p).2
      (DonorPackedDag.checkCached (extract s r p).1 c).2 ha.2
    simp only [checkSlotsMemo, checkSlots]
    split
    · rename_i h
      have ht : DonorPackedContent.check (extract s r p).1 = true :=
        ha.1.symm.trans h
      simpa only [ht, Bool.true_and] using hb
    · rename_i h
      have ht : DonorPackedContent.check (extract s r p).1 = false := by
        cases he : DonorPackedContent.check (extract s r p).1
        · rfl
        · exact False.elim (h (ha.1.trans he))
      exact ⟨by simp [ht], ha.2⟩

def checkWithSlots (ss : List (Nat × Nat)) (a b : Expression 6) : Bool :=
  (checkSlotsMemo ss (compile (.subtract a b)) []).1

theorem equal_of_checkWithSlots {R : Type*} [CommRing R] (x : Fin 6 → R)
    (ss : List (Nat × Nat)) (a b : Expression 6)
    (h : checkWithSlots ss a b=true) :
    SparseExpression.evaluate x a=SparseExpression.evaluate x b := by
  have hm := (checkSlotsMemo_sound ss (compile (.subtract a b)) []
    DonorPackedDag.empty_valid).1
  have hh : checkSlots ss (compile (.subtract a b)) = true := hm.symm.trans h
  have hz := evaluate_zero_of_checkSlots x ss (compile (.subtract a b)) hh
  rw [evaluate_compile] at hz
  exact sub_eq_zero.mp hz

end Brent.Paper2.Nonlinear.DonorPackedFrame
