import Brent.Paper2.Archive.TransportCheck
import Mathlib.Tactic.Ring

/-! Exact homogeneous substitution of rational coordinates into a
sparse polynomial. The soundness statement is over an arbitrary
commutative ring, including nonreduced rings, and requires only the
multiplicative fraction equations. -/
namespace Brent.Paper2.Archive.SparsePullback
open SparseRat TransportCheck
open scoped BigOperators

def normal (p : Poly) : Poly := collapse (sortTerms p)
@[simp] theorem denote_normal (p : Poly) : denote (normal p)=denote p := by
  rw [normal,denote_collapse,denote_sortTerms]

def scalar (q : Rat) : Poly := [(fun _ => 0,q)]
@[simp] theorem denote_scalar (q : Rat) : denote (scalar q)=MvPolynomial.C q := by
  have h : ex (fun _ : Fin 6 => (0 : Nat))=0 := by ext i; simp [ex]
  simp [scalar,mono,h,MvPolynomial.monomial_zero]

def mulN (p q : Poly) : Poly := normal (mul p q)
@[simp] theorem denote_mulN (p q : Poly) :
    denote (mulN p q)=denote p*denote q := by simp [mulN]

def power (p : Poly) : Nat → Poly
  | 0 => scalar 1
  | n+1 => mulN (power p n) p

@[simp] theorem denote_power (p : Poly) (n : Nat) :
    denote (power p n)=(denote p)^n := by
  induction n with
  | zero => simp [power]
  | succ n ih => simp [power,ih,pow_succ]

def product : List Poly → Poly
  | [] => scalar 1
  | p::ps => mulN p (product ps)

theorem denote_product (ps : List Poly) :
    denote (product ps)=(ps.map denote).prod := by
  induction ps with
  | nil => simp [product]
  | cons p ps ih => simp [product,ih]

def prodFin {n : Nat} (f : Fin n → Poly) : Poly := product (List.ofFn f)

theorem denote_prodFin {n : Nat} (f : Fin n → Poly) :
    denote (prodFin f)=∏ i, denote (f i) := by
  rw [prodFin,denote_product,← List.ofFn_comp',List.prod_ofFn]

def bound (p : Poly) (i : Fin 6) : Nat :=
  p.foldr (fun t n => max (t.1 i) n) 0

theorem le_bound {p : Poly} {t : Term 6} (ht : t∈p) (i : Fin 6) :
    t.1 i≤bound p i := by
  induction p with
  | nil => simp at ht
  | cons x p ih =>
    rcases List.mem_cons.mp ht with rfl|h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def common (d : Fin 6 → Poly) (b : Fin 6 → Nat) : Poly :=
  prodFin fun i => power (d i) (b i)

def liftTerm (n d : Fin 6 → Poly) (b : Fin 6 → Nat) (t : Term 6) : Poly :=
  mulN (scalar t.2) (prodFin fun i =>
    mulN (power (n i) (t.1 i)) (power (d i) (b i-t.1 i)))

def pullback (n d : Fin 6 → Poly) (b : Fin 6 → Nat) (p : Poly) : Poly :=
  normal (sums (p.map (liftTerm n d b)))

variable {R : Type*} [CommRing R]

noncomputable def evalCoordinates (E : P 6 →+* R) (x : Fin 6 → R) : P 6 →+* R :=
  MvPolynomial.eval₂Hom (E.comp MvPolynomial.C) x

theorem liftTerm_eval (E : P 6 →+* R) (x : Fin 6 → R)
    (n d : Fin 6 → Poly) (b : Fin 6 → Nat) (t : Term 6)
    (hx : ∀ i, E (denote (d i))*x i=E (denote (n i)))
    (hb : ∀ i, t.1 i≤b i) :
    E (denote (liftTerm n d b t))=
      E (denote (common d b))*evalCoordinates E x (mono t) := by
  classical
  have hp (i : Fin 6) :
      E (denote (n i))^(t.1 i)*E (denote (d i))^(b i-t.1 i)=
        E (denote (d i))^(b i)*x i^(t.1 i) := by
    rw [← hx i,mul_pow]
    have hd : E (denote (d i))^(b i)=
        E (denote (d i))^(b i-t.1 i)*E (denote (d i))^(t.1 i) := by
      rw [← pow_add,Nat.sub_add_cancel (hb i)]
    rw [hd]
    ring
  have he : evalCoordinates E x (mono t) =
      E (MvPolynomial.C t.2)*∏ i : Fin 6, x i^(t.1 i) := by
    unfold evalCoordinates mono
    rw [MvPolynomial.eval₂Hom_monomial,Finsupp.prod_fintype]
    · simp [ex]
    · intro i; simp
  simp only [liftTerm,common,denote_mulN,denote_scalar,denote_prodFin,denote_power,
    map_mul,map_prod,map_pow,he]
  simp_rw [hp]
  rw [Finset.prod_mul_distrib]
  ring

theorem pullback_eval (E : P 6 →+* R) (x : Fin 6 → R)
    (n d : Fin 6 → Poly) (b : Fin 6 → Nat) (p : Poly)
    (hx : ∀ i, E (denote (d i))*x i=E (denote (n i)))
    (hb : ∀ t∈p, ∀ i, t.1 i≤b i) :
    E (denote (pullback n d b p))=
      E (denote (common d b))*evalCoordinates E x (denote p) := by
  have h : E (denote (sums (p.map (liftTerm n d b))))=
      E (denote (common d b))*evalCoordinates E x (denote p) := by
    induction p with
    | nil => simp [sums]
    | cons t p ih =>
      have ht := hb t (List.mem_cons_self ..)
      have hp : ∀ u∈p, ∀ i, u.1 i≤b i :=
        fun u hu => hb u (List.mem_cons_of_mem _ hu)
      change E (denote (liftTerm n d b t++sums (p.map (liftTerm n d b))))=_
      rw [denote_append,map_add,ih hp,liftTerm_eval E x n d b t hx ht,
        denote_cons,map_add,mul_add]
  simpa [pullback] using h

end Brent.Paper2.Archive.SparsePullback
