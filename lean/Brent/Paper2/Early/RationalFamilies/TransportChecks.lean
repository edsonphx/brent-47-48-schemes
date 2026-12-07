import Brent.Paper2.Early.RationalFamilies.Transport

namespace Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

def sum4 (f : Fin 4 → Coeffs) : Coeffs :=
  add (f 0) (add (f 1) (add (f 2) (f 3)))

def sumEntry (f : Entry → Coeffs) : Coeffs :=
  sum4 (fun i => sum4 (fun j => f (i,j)))

theorem eval_sum4 {K : Type*} [CommRing K] (t : K) (f : Fin 4 → Coeffs) :
    eval t (sum4 f) = ∑ i : Fin 4, eval t (f i) := by
  simp [sum4, eval_add, Fin.sum_univ_succ]

theorem eval_sumEntry {K : Type*} [CommRing K] (t : K) (f : Entry → Coeffs) :
    eval t (sumEntry f) = ∑ a : Entry, eval t (f a) := by
  simp [sumEntry, eval_sum4, Fintype.sum_prod_type]

theorem eval_intCast {K : Type*} [CommRing K] (t : ℤ) (p : Coeffs) :
    ((eval t p : ℤ) : K) = eval (t : K) p := by
  induction p with
  | nil => simp [eval]
  | cons a p ih => simp [eval, ih]

structure PolyMap where
  den : Coeffs
  coeff : Entry → Entry → Coeffs

def PolyMap.at {K : Type*} [Field K] (M : PolyMap) (t : K) (a i : Entry) : K :=
  eval t (M.coeff a i) / eval t M.den

/-- Numerator of the normalized transported base factor minus the actual
LWH factor, with all denominators cleared. -/
def anchorResidual (D : Family) (M : PolyMap)
    (F : Entry → Terms → Coeffs) (wn wd : Coeffs) (s : Terms) (a : Entry) : Coeffs :=
  add (mul (mul wn D.den)
      (sumEntry (fun i => scale (eval (2 : ℤ) (F i s)) (M.coeff a i))))
    (scale (-1) (mul (mul wd M.den) (scale (eval (2 : ℤ) D.den) (F a s))))

def anchorCheck (D : Family) (M : PolyMap) (F : Entry → Terms → Coeffs)
    (wn wd : Coeffs) (s : Terms) (a : Entry) : Bool :=
  zeroCoeffs (anchorResidual D M F wn wd s a)

theorem anchorFactor {K : Type*} [Field K] (t : K) (D : Family) (M : PolyMap)
    (F : Entry → Terms → Coeffs) (wn wd : Coeffs) (s : Terms) (a : Entry)
    (hd : eval t D.den ≠ 0) (hd2 : eval (2 : K) D.den ≠ 0)
    (hm : eval t M.den ≠ 0) (hw : eval t wd ≠ 0)
    (hc : anchorCheck D M F wn wd s a = true) :
    (eval t wn / eval t wd) *
      (∑ i : Entry, M.at t a i * (eval (2 : K) (F i s) / eval (2 : K) D.den)) =
      eval t (F a s) / eval t D.den := by
  have hz := eval_zero t (anchorResidual D M F wn wd s a) hc
  simp only [anchorResidual, eval_add, eval_mul, eval_scale, eval_sumEntry,
    eval_intCast, Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_one_mul,
    ← sub_eq_add_neg] at hz
  have hs : (∑ i : Entry, M.at t a i *
      (eval (2 : K) (F i s) / eval (2 : K) D.den)) =
      (∑ i : Entry, eval (2 : K) (F i s) * eval t (M.coeff a i)) /
        (eval t M.den * eval (2 : K) D.den) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    unfold PolyMap.at
    field_simp [hm, hd2] <;> ring
  rw [hs]
  field_simp [hd, hd2, hm, hw]
  linear_combination hz

/-- Fixed chart factors, as polynomial identities at every h in the domain. -/
def fixedResidual (D C : Family) (F G : Entry → Terms → Coeffs)
    (s : Terms) (a : Entry) : Coeffs :=
  add (scale (eval (2 : ℤ) D.den) (G a s))
      (scale (-eval (2 : ℤ) (F a s)) C.den)

def fixedCheck (D C : Family) (F G : Entry → Terms → Coeffs)
    (s : Terms) (a : Entry) : Bool :=
  zeroCoeffs (fixedResidual D C F G s a)

theorem fixedFactor {K : Type*} [Field K] (h : K) (D C : Family)
    (F G : Entry → Terms → Coeffs) (s : Terms) (a : Entry)
    (hd : eval (2 : K) D.den ≠ 0) (hc : eval h C.den ≠ 0)
    (hf : fixedCheck D C F G s a = true) :
    eval h (G a s) / eval h C.den = eval (2 : K) (F a s) / eval (2 : K) D.den := by
  have hz := eval_zero h (fixedResidual D C F G s a) hf
  simp only [fixedResidual, eval_add, eval_scale, Int.cast_neg, eval_intCast,
    Int.cast_ofNat] at hz
  field_simp [hd, hc]
  linear_combination hz

/-- Integer equality of the actual chart factors at h=0 and D(2). -/
def zeroAnchorCheck (D C : Family) (F G : Entry → Terms → Coeffs)
    (s : Terms) (a : Entry) : Bool :=
  decide (eval (0 : ℤ) (G a s) * eval (2 : ℤ) D.den =
    eval (2 : ℤ) (F a s) * eval (0 : ℤ) C.den)

theorem zeroAnchorFactor {K : Type*} [Field K] (D C : Family)
    (F G : Entry → Terms → Coeffs) (s : Terms) (a : Entry)
    (hd : eval (2 : K) D.den ≠ 0) (hc : eval (0 : K) C.den ≠ 0)
    (hf : zeroAnchorCheck D C F G s a = true) :
    eval (0 : K) (G a s) / eval (0 : K) C.den =
      eval (2 : K) (F a s) / eval (2 : K) D.den := by
  have hz : eval (0 : ℤ) (G a s) * eval (2 : ℤ) D.den =
      eval (2 : ℤ) (F a s) * eval (0 : ℤ) C.den := of_decide_eq_true hf
  have hk := congrArg (fun z : ℤ => (z : K)) hz
  simp only [Int.cast_mul, eval_intCast, Int.cast_ofNat, Int.cast_zero] at hk
  exact (div_eq_div_iff hc hd).2 hk

inductive Weight where
  | one | tOverTwo | twoOverT
  deriving DecidableEq

def Weight.num : Weight → Coeffs
  | .one => [1]
  | .tOverTwo => [0,1]
  | .twoOverT => [2]

def Weight.den : Weight → Coeffs
  | .one => [1]
  | .tOverTwo => [2]
  | .twoOverT => [0,1]

def Weight.inv : Weight → Weight
  | .one => .one
  | .tOverTwo => .twoOverT
  | .twoOverT => .tOverTwo

def Weight.at {K : Type*} [Field K] (w : Weight) (t : K) : K :=
  eval t w.num / eval t w.den

theorem Weight.den_ne {K : Type*} [Field K] [CharZero K]
    (w : Weight) (t : K) (ht : t ≠ 0) : eval t w.den ≠ 0 := by
  cases w <;> simp [Weight.den, eval, ht]

theorem Weight.mul_inv {K : Type*} [Field K] [CharZero K]
    (w : Weight) (t : K) (ht : t ≠ 0) : w.at t * w.inv.at t = 1 := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  have hp : t / 2 * (2 / t) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : K) t, div_self (mul_ne_zero ht h2)]
  have hq : (2 : K) / t * (t / 2) = 1 := by
    rw [mul_comm]
    exact hp
  cases w
  · norm_num [Weight.at, Weight.inv, Weight.num, Weight.den, eval]
  · simpa [Weight.at, Weight.inv, Weight.num, Weight.den, eval] using hp
  · simpa [Weight.at, Weight.inv, Weight.num, Weight.den, eval] using hq

end Brent.Paper2.Early.RationalFamilies
