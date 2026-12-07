import Brent.Paper2.Archive.SparseExpression

/-! Compositional certificates for the existing sparse-expression evaluator.
Each operation is checked against literal candidate polynomials by SparseRat's
original zero test. The semantic lemmas compose those checked equalities;
no alternative polynomial normalizer is defined here. -/
namespace Brent.Paper2.Archive.SparseExpression
open SparseRat

set_option Elab.async false

theorem denote_eq_of_check {n : Nat} (a b : Sparse n)
    (h : check (a ++ neg b) = true) : denote a = denote b := by
  have hz := zero_of_check _ h
  simp only [denote_append, denote_neg] at hz
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hz)

theorem literal_certificate {n : Nat} (p : Expression n) (a : Sparse n)
    (h : check (encode p ++ neg a) = true) :
    denote (encode p) = denote a :=
  denote_eq_of_check (encode p) a h

theorem add_certificate {n : Nat} (p q : Expression n) (a b c : Sparse n)
    (hp : denote (encode p) = denote a)
    (hq : denote (encode q) = denote b)
    (h : check ((a ++ b) ++ neg c) = true) :
    denote (encode (.add p q)) = denote c := by
  calc
    _ = denote a + denote b := by
      simp only [encode, denote_normalize, denote_append, hp, hq]
    _ = denote c := by
      simpa only [denote_append] using denote_eq_of_check (a ++ b) c h

theorem subtract_certificate {n : Nat} (p q : Expression n) (a b c : Sparse n)
    (hp : denote (encode p) = denote a)
    (hq : denote (encode q) = denote b)
    (h : check ((a ++ neg b) ++ neg c) = true) :
    denote (encode (.subtract p q)) = denote c := by
  calc
    _ = denote a + -denote b := by
      simp only [encode, denote_normalize, denote_append, denote_neg, hp, hq]
    _ = denote c := by
      simpa only [denote_append, denote_neg] using
        denote_eq_of_check (a ++ neg b) c h

theorem multiply_certificate {n : Nat} (p q : Expression n) (a b c : Sparse n)
    (hp : denote (encode p) = denote a)
    (hq : denote (encode q) = denote b)
    (h : check (mul a b ++ neg c) = true) :
    denote (encode (.multiply p q)) = denote c := by
  calc
    _ = denote a * denote b := by
      simp only [encode, denote_normalize, denote_mul, hp, hq]
    _ = denote c := by
      simpa only [denote_mul] using denote_eq_of_check (mul a b) c h

theorem negate_certificate {n : Nat} (p : Expression n) (a b : Sparse n)
    (hp : denote (encode p) = denote a)
    (h : check (neg a ++ neg b) = true) :
    denote (encode (.negate p)) = denote b := by
  calc
    _ = -denote a := by simp only [encode, denote_neg, hp]
    _ = denote b := by
      simpa only [denote_neg] using denote_eq_of_check (neg a) b h

theorem power_certificate {n : Nat} (p : Expression n) (k : Nat) (a b : Sparse n)
    (hp : denote (encode p) = denote a)
    (h : check (power a k ++ neg b) = true) :
    denote (encode (.power p k)) = denote b := by
  calc
    _ = (denote a) ^ k := by simp only [encode, denote_power, hp]
    _ = denote b := by
      simpa only [denote_power] using denote_eq_of_check (power a k) b h

/-- Every local closed check is retained in the final field equality. -/
theorem equal_of_certificates {n : Nat} {K : Type*} [Field K] [CharZero K]
    (x : Fin n → K) (p q : Expression n) (a b : Sparse n)
    (hp : denote (encode p) = denote a)
    (hq : denote (encode q) = denote b)
    (h : check (a ++ neg b) = true) :
    evaluate x p = evaluate x q := by
  have he := hp.trans ((denote_eq_of_check a b h).trans hq.symm)
  have hv := congrArg (MvPolynomial.eval₂Hom (Rat.castHom K) x) he
  simpa only [evaluate_encode] using hv

end Brent.Paper2.Archive.SparseExpression
