import Brent.Paper2.Archive.SparseRat
import Mathlib.Data.Rat.Cast.CharZero

/-! Arithmetic-expression certificates using the existing exact sparse
checker. This frontend only translates syntax and proves its evaluation;
sorting, coefficient merging and the final zero test are SparseRat's. -/
namespace Brent.Paper2.Archive.SparseExpression
open SparseRat

inductive Expression (n : Nat) where
  | atom : Fin n → Expression n
  | zero : Expression n
  | one : Expression n
  | natural : Nat → Expression n
  | add : Expression n → Expression n → Expression n
  | subtract : Expression n → Expression n → Expression n
  | multiply : Expression n → Expression n → Expression n
  | negate : Expression n → Expression n
  | power : Expression n → Nat → Expression n

/-- Decorate each term with its exponent key before sorting. The
comparison no longer evaluates the full exponent function at every
comparison. The exponent vector itself is retained, so key collisions
cannot identify distinct monomials. -/
def sortWithCachedKey {n : Nat} (p : Sparse n) : Sparse n :=
  (StructuralMergeSort.sort
    (p.map (fun t : Term n => (key t.1,t)))
    (fun x y => decide (x.1 ≤ y.1))).map Prod.snd

/-- Exact stable-order equivalence, including colliding keys. No
injectivity of the packed key or bound on the exponents is needed. -/
theorem sortWithCachedKey_eq {n : Nat} (p : Sparse n) :
    sortWithCachedKey p = sortTerms p := by
  rw [sortWithCachedKey,StructuralMergeSort.sort_eq_mergeSort,sortTerms_eq_mergeSort]
  have h :
      (p.mergeSort (fun x y => decide (key x.1 ≤ key y.1))).map
        (fun t : Term n => (key t.1,t)) =
      (p.map (fun t : Term n => (key t.1,t))).mergeSort
        (fun x y => decide (x.1 ≤ y.1)) :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  rw [← h]
  simp [List.map_map,Function.comp_def]

def normalize {n : Nat} (p : Sparse n) : Sparse n :=
  collapse (sortWithCachedKey p)

/-- The optimized normalizer returns the original sparse list, not
merely a polynomial with the same evaluation. -/
theorem normalize_eq {n : Nat} (p : Sparse n) :
    normalize p = collapse (sortTerms p) := by
  rw [normalize,sortWithCachedKey_eq]

theorem denote_normalize {n : Nat} (p : Sparse n) :
    denote (normalize p)=denote p := by
  rw [normalize_eq,denote_collapse,denote_sortTerms]

def natural {n : Nat} (a : Nat) : Sparse n := [(fun _ => 0,(a : Rat))]
def atom {n : Nat} (i : Fin n) : Sparse n :=
  [(fun j => if j=i then 1 else 0,1)]

theorem denote_natural {n : Nat} (a : Nat) :
    denote (natural (n := n) a)=(a : P n) := by
  have hz : ex (fun _ : Fin n => (0 : Nat))=0 := by ext i; simp [ex]
  simp [natural,mono,hz,MvPolynomial.monomial_zero]

theorem denote_atom {n : Nat} (i : Fin n) :
    denote (atom i)=MvPolynomial.X i := by
  have he : ex (fun j : Fin n => if j=i then 1 else 0)=Finsupp.single i 1 := by
    ext j
    simp [ex,Finsupp.single_apply,eq_comm]
  simp [atom,mono,he,MvPolynomial.X]

def power {n : Nat} (p : Sparse n) : Nat → Sparse n
  | 0 => natural 1
  | k+1 => normalize (mul (power p k) p)

theorem denote_power {n : Nat} (p : Sparse n) (k : Nat) :
    denote (power p k)=(denote p)^k := by
  induction k with
  | zero => simp [power,denote_natural]
  | succ k ih =>
    simp only [power,denote_normalize,denote_mul,ih,pow_succ]

def encode {n : Nat} : Expression n → Sparse n
  | .atom i => atom i
  | .zero => []
  | .one => natural 1
  | .natural a => natural a
  | .add p q => normalize (encode p++encode q)
  | .subtract p q => normalize (encode p++neg (encode q))
  | .multiply p q => normalize (mul (encode p) (encode q))
  | .negate p => neg (encode p)
  | .power p k => power (encode p) k

def evaluate {n : Nat} {R : Type*} [CommRing R]
    (x : Fin n → R) : Expression n → R
  | .atom i => x i
  | .zero => 0
  | .one => 1
  | .natural a => a
  | .add p q => evaluate x p+evaluate x q
  | .subtract p q => evaluate x p-evaluate x q
  | .multiply p q => evaluate x p*evaluate x q
  | .negate p => -evaluate x p
  | .power p k => (evaluate x p)^k

set_option Elab.async false

theorem denote_encode {n : Nat} (p : Expression n) :
    denote (encode p)=evaluate (fun i => MvPolynomial.X i) p := by
  induction p with
  | atom i => exact denote_atom i
  | zero => rfl
  | one => simpa only [encode,evaluate,Nat.cast_one] using denote_natural (n := n) 1
  | natural a => exact denote_natural a
  | add p q hp hq =>
    simp only [encode,denote_normalize,denote_append,hp,hq,evaluate]
  | subtract p q hp hq =>
    simp only [encode,denote_normalize,denote_append,denote_neg,hp,hq,evaluate,sub_eq_add_neg]
  | multiply p q hp hq =>
    simp only [encode,denote_normalize,denote_mul,hp,hq,evaluate]
  | negate p hp => simp only [encode,denote_neg,hp,evaluate]
  | power p k hp => simp only [encode,denote_power,hp,evaluate]

theorem evaluate_hom {n : Nat} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : Fin n → R) (p : Expression n) :
    f (evaluate x p)=evaluate (fun i => f (x i)) p := by
  induction p with
  | atom i => rfl
  | zero => exact map_zero f
  | one => exact map_one f
  | natural a => exact map_natCast f a
  | add p q hp hq => simp only [evaluate,map_add,hp,hq]
  | subtract p q hp hq => simp only [evaluate,map_sub,hp,hq]
  | multiply p q hp hq => simp only [evaluate,map_mul,hp,hq]
  | negate p hp => simp only [evaluate,map_neg,hp]
  | power p k hp => simp only [evaluate,map_pow,hp]

theorem evaluate_encode {n : Nat} {K : Type*} [Field K] [CharZero K]
    (x : Fin n → K) (p : Expression n) :
    MvPolynomial.eval₂Hom (Rat.castHom K) x (denote (encode p))=
      evaluate x p := by
  rw [denote_encode,evaluate_hom]
  simp only [MvPolynomial.eval₂Hom_X']

/-- The only closed computational premise is the original archive checker. -/
theorem equal_of_check {n : Nat} {K : Type*} [Field K] [CharZero K]
    (x : Fin n → K) (p q : Expression n)
    (h : check (encode p++neg (encode q))=true) :
    evaluate x p=evaluate x q := by
  have hzero := congrArg (MvPolynomial.eval₂Hom (Rat.castHom K) x)
    (zero_of_check _ h)
  simp only [denote_append,denote_neg,map_add,map_neg,map_zero,
    evaluate_encode] at hzero
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hzero)

end Brent.Paper2.Archive.SparseExpression
