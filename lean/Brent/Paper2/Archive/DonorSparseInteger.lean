import Brent.Paper2.Archive.SparseExpression
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Exact integer sparse arithmetic for donor certificates.

The old rational normalizer constructs an entire Cartesian product and
stores exponent functions. Here exponents are six explicit naturals,
coefficients are integers, and the sort key is cached. A multiplication
is split before constructing large products. Sorted subresults are
merged without sorting them again. Keys are used only for ordering:
the actual six exponents must agree before terms are combined.

All operations have a denotation theorem over an arbitrary commutative
ring. The only closed premise of the final equality is a Boolean check
of the complete integer polynomial, not a numerical sample. -/
namespace Brent.Paper2.Archive.DonorSparseInteger
open SparseExpression (Expression)
set_option Elab.async false

structure Exponent where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  deriving DecidableEq

def zeroExp : Exponent := ⟨0,0,0,0,0,0⟩

def basisExp (i : Fin 6) : Exponent :=
  ⟨if i.val=0 then 1 else 0, if i.val=1 then 1 else 0,
    if i.val=2 then 1 else 0, if i.val=3 then 1 else 0,
    if i.val=4 then 1 else 0, if i.val=5 then 1 else 0⟩

def addExp (x y : Exponent) : Exponent :=
  ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e,x.f+y.f⟩

def exponentKey (x : Exponent) : Nat :=
  x.a+64*x.b+4096*x.c+262144*x.d+16777216*x.e+1073741824*x.f

structure Term where
  exponent : Exponent
  key : Nat
  coeff : Int

abbrev Sparse := List Term

def mkTerm (e : Exponent) (c : Int) : Term := ⟨e,exponentKey e,c⟩

def natural (a : Nat) : Sparse := [mkTerm zeroExp (Int.ofNat a)]
def atom (i : Fin 6) : Sparse := [mkTerm (basisExp i) 1]

def keyLE (x y : Term) : Bool := decide (x.key ≤ y.key)

def neg (a : Sparse) : Sparse := a.map fun t => {t with coeff := -t.coeff}

def mulTerm (a b : Term) : Term :=
  ⟨addExp a.exponent b.exponent,a.key+b.key,a.coeff*b.coeff⟩

def rawMul (a b : Sparse) : Sparse :=
  a.flatMap fun t => b.map (mulTerm t)

def combineHead (x : Term) (a : Sparse) : Sparse :=
  if x.coeff=0 then a else
  match a with
  | [] => [x]
  | y::ys =>
    if x.exponent=y.exponent then
      let c := x.coeff+y.coeff
      if c=0 then ys else {x with coeff := c}::ys
    else x::y::ys

def collapse (a : Sparse) : Sparse := a.foldr combineHead []

def normalize (a : Sparse) : Sparse :=
  collapse (StructuralMergeSort.sort a keyLE)

def mergeAdd (a b : Sparse) : Sparse :=
  collapse (StructuralMergeSort.merge keyLE a b)

/-- Construct at most 256 raw products per leaf except at the explicit
fuel fallback. Neither branch assumes that keys are injective. -/
def mulFuel : Nat → Sparse → Sparse → Sparse
  | 0,a,b => normalize (rawMul a b)
  | fuel+1,a,b =>
    if a.length*b.length ≤ 256 then normalize (rawMul a b)
    else if b.length ≤ a.length then
      let mid := a.length/2
      mergeAdd (mulFuel fuel (a.take mid) b) (mulFuel fuel (a.drop mid) b)
    else
      let mid := b.length/2
      mergeAdd (mulFuel fuel a (b.take mid)) (mulFuel fuel a (b.drop mid))

def mul (a b : Sparse) : Sparse := mulFuel 64 a b

def power (a : Sparse) : Nat → Sparse
  | 0 => natural 1
  | k+1 => mul (power a k) a

def encode : Expression 6 → Sparse
  | .atom i => atom i
  | .zero => []
  | .one => natural 1
  | .natural a => natural a
  | .add p q => mergeAdd (encode p) (encode q)
  | .subtract p q => mergeAdd (encode p) (neg (encode q))
  | .multiply p q => mul (encode p) (encode q)
  | .negate p => neg (encode p)
  | .power p k => power (encode p) k

def check (p q : Expression 6) : Bool :=
  (mergeAdd (encode p) (neg (encode q))).isEmpty

section Soundness
variable {R : Type*} [CommRing R]

def monomial (x : Fin 6 → R) (e : Exponent) : R :=
  x 0^e.a*x 1^e.b*x 2^e.c*x 3^e.d*x 4^e.e*x 5^e.f

def evalTerm (x : Fin 6 → R) (t : Term) : R :=
  (t.coeff : R)*monomial x t.exponent

def denote (x : Fin 6 → R) (a : Sparse) : R := (a.map (evalTerm x)).sum

@[simp] theorem denote_nil (x : Fin 6 → R) : denote x []=0 := rfl
@[simp] theorem denote_cons (x : Fin 6 → R) (t : Term) (a : Sparse) :
    denote x (t::a)=evalTerm x t+denote x a := rfl

theorem denote_append (x : Fin 6 → R) (a b : Sparse) :
    denote x (a++b)=denote x a+denote x b := by
  simp [denote,List.map_append,List.sum_append]

theorem denote_natural (x : Fin 6 → R) (a : Nat) :
    denote x (natural a)=(a : R) := by
  simp [natural,mkTerm,evalTerm,monomial,zeroExp]

theorem denote_atom (x : Fin 6 → R) (i : Fin 6) :
    denote x (atom i)=x i := by
  fin_cases i <;> norm_num [atom,mkTerm,evalTerm,monomial,basisExp] <;>
    first | rfl | (apply congrArg x; apply Fin.ext; rfl)

theorem denote_neg (x : Fin 6 → R) (a : Sparse) :
    denote x (neg a)= -denote x a := by
  induction a with
  | nil => simp [neg]
  | cons t a ih =>
    change evalTerm x {t with coeff := -t.coeff}+denote x (neg a) =
      -(evalTerm x t+denote x a)
    rw [ih]
    simp only [evalTerm,Int.cast_neg]
    ring

theorem eval_mulTerm (x : Fin 6 → R) (a b : Term) :
    evalTerm x (mulTerm a b)=evalTerm x a*evalTerm x b := by
  simp only [mulTerm,evalTerm,monomial,addExp,Int.cast_mul,pow_add]
  ring

private theorem denote_map_mulTerm (x : Fin 6 → R) (a : Term) (b : Sparse) :
    denote x (b.map (mulTerm a))=evalTerm x a*denote x b := by
  induction b with
  | nil => simp
  | cons t b ih =>
    simp only [List.map_cons,denote_cons,eval_mulTerm,ih,mul_add]

theorem denote_rawMul (x : Fin 6 → R) (a b : Sparse) :
    denote x (rawMul a b)=denote x a*denote x b := by
  induction a with
  | nil => simp [rawMul]
  | cons t a ih =>
    change denote x (b.map (mulTerm t)++rawMul a b)=_
    rw [denote_append,denote_map_mulTerm,ih,denote_cons,add_mul]

theorem denote_combineHead (x : Fin 6 → R) (t : Term) (a : Sparse) :
    denote x (combineHead t a)=evalTerm x t+denote x a := by
  by_cases ht : t.coeff=0
  · simp [combineHead,ht,evalTerm]
  · cases a with
    | nil => simp [combineHead,ht]
    | cons u a =>
      by_cases he : t.exponent=u.exponent
      · by_cases hz : t.coeff+u.coeff=0
        · have hc := congrArg (fun c : Int => (c : R)) hz
          simp only [Int.cast_add,Int.cast_zero] at hc
          simp only [combineHead,if_neg ht,if_pos he,if_pos hz,if_true,denote_cons,evalTerm,he]
          rw [← add_assoc,← add_mul,hc,zero_mul,zero_add]
        · simp only [combineHead,if_neg ht,if_pos he,if_neg hz,if_true,denote_cons,evalTerm,he,Int.cast_add]
          ring
      · simp only [combineHead,if_neg ht,if_neg he,denote_cons]

theorem denote_collapse (x : Fin 6 → R) (a : Sparse) :
    denote x (collapse a)=denote x a := by
  induction a with
  | nil => rfl
  | cons t a ih =>
    change denote x (combineHead t (collapse a))=_
    rw [denote_combineHead,ih,denote_cons]

theorem denote_normalize (x : Fin 6 → R) (a : Sparse) :
    denote x (normalize a)=denote x a := by
  unfold normalize
  rw [denote_collapse]
  exact ((StructuralMergeSort.perm a keyLE).map (evalTerm x)).sum_eq

theorem denote_mergeAdd (x : Fin 6 → R) (a b : Sparse) :
    denote x (mergeAdd a b)=denote x a+denote x b := by
  unfold mergeAdd
  rw [denote_collapse,StructuralMergeSort.merge_eq,← denote_append]
  exact ((List.merge_perm_append keyLE (xs:=a) (ys:=b)).map (evalTerm x)).sum_eq

theorem denote_mulFuel (x : Fin 6 → R) (fuel : Nat) (a b : Sparse) :
    denote x (mulFuel fuel a b)=denote x a*denote x b := by
  induction fuel generalizing a b with
  | zero => simp only [mulFuel,denote_normalize,denote_rawMul]
  | succ fuel ih =>
    simp only [mulFuel]
    split
    · rw [denote_normalize,denote_rawMul]
    · split
      · rw [denote_mergeAdd,ih,ih,← add_mul,← denote_append,List.take_append_drop]
      · rw [denote_mergeAdd,ih,ih,← mul_add,← denote_append,List.take_append_drop]

theorem denote_mul (x : Fin 6 → R) (a b : Sparse) :
    denote x (mul a b)=denote x a*denote x b :=
  denote_mulFuel x 64 a b

theorem denote_power (x : Fin 6 → R) (a : Sparse) (k : Nat) :
    denote x (power a k)=(denote x a)^k := by
  induction k with
  | zero => simp [power,denote_natural]
  | succ k ih => simp only [power,denote_mul,ih,pow_succ]

theorem denote_encode (x : Fin 6 → R) (p : Expression 6) :
    denote x (encode p)=SparseExpression.evaluate x p := by
  induction p with
  | atom i => exact denote_atom x i
  | zero => rfl
  | one => simpa only [encode,SparseExpression.evaluate,Nat.cast_one] using denote_natural x 1
  | natural a => exact denote_natural x a
  | add p q hp hq => simp only [encode,denote_mergeAdd,hp,hq,SparseExpression.evaluate]
  | subtract p q hp hq =>
    simp only [encode,denote_mergeAdd,denote_neg,hp,hq,SparseExpression.evaluate,sub_eq_add_neg]
  | multiply p q hp hq => simp only [encode,denote_mul,hp,hq,SparseExpression.evaluate]
  | negate p hp => simp only [encode,denote_neg,hp,SparseExpression.evaluate]
  | power p k hp => simp only [encode,denote_power,hp,SparseExpression.evaluate]

/-- Exact certificate soundness, independent of ordering, key collisions,
the multiplication threshold, or a native implementation. -/
theorem equal_of_check (x : Fin 6 → R) (p q : Expression 6)
    (h : check p q=true) :
    SparseExpression.evaluate x p=SparseExpression.evaluate x q := by
  have he : mergeAdd (encode p) (neg (encode q))=[] := by simpa [check] using h
  have hz := congrArg (denote x) he
  simp only [denote_mergeAdd,denote_neg,denote_encode,denote_nil] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

end Soundness
end Brent.Paper2.Archive.DonorSparseInteger
