import Brent.Paper2.Early.FamilyDegeneration.LoopFrames
import Brent.Paper2.Early.LwhInvariants

/-! Exact square-free degree-four determinant coefficients on the
two actual LWH endpoint label sets. Coefficient extraction is
connected to the generic polynomial invariant, not substituted
by a numerical determinant test. -/
namespace Brent.Paper2.Early.FamilyDegeneration.EndpointDeterminants
open Brent.Paper2.Early.RationalFamilies
open Brent.Paper2.Early.FamilyDegeneration.Frames (family denominator_ne)
open Brent.Paper2.Early.LwhInvariants
open MvPolynomial
open scoped BigOperators

def squarefree : Fin 4 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1 + Finsupp.single 3 1

def distinct (i j k l : Fin 4) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l

instance (i j k l : Fin 4) : Decidable (distinct i j k l) := by
  unfold distinct
  infer_instance

theorem exponent_eq (i j k l : Fin 4) :
    Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single k 1 + Finsupp.single l 1 =
      squarefree ↔ distinct i j k l := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide +kernel

section
variable {R : Type*} [CommRing R]

def lin (a : Fin 4 → R) : MvPolynomial (Fin 4) R :=
  ∑ i, MvPolynomial.monomial (Finsupp.single i 1) (a i)

def mixedProduct (a b c d : Fin 4 → R) : R :=
  ∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
    if distinct i j k l then a i*b j*c k*d l else 0

theorem coeff_lin_product (a b c d : Fin 4 → R) :
    coeff squarefree (lin a * lin b * lin c * lin d) = mixedProduct a b c d := by
  classical
  simp only [lin, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul, MvPolynomial.coeff_monomial, exponent_eq, mixedProduct]

theorem pencil_entry (Y : Fin 4 → Matrix (Fin 4) (Fin 4) R) (i j : Fin 4) :
    pencil Y Finset.univ i j = lin (fun s => Y s i j) := by
  unfold pencil lin
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [mul_comm, MvPolynomial.C_mul_X_eq_monomial]

/-- The four by four determinant in its fully expanded form. -/
theorem det4_formula (A : Matrix (Fin 4) (Fin 4) R) : A.det =
    A 0 0 * A 1 1 * A 2 2 * A 3 3
     - A 0 0 * A 1 1 * A 2 3 * A 3 2
     - A 0 0 * A 1 2 * A 2 1 * A 3 3
     + A 0 0 * A 1 2 * A 2 3 * A 3 1
     + A 0 0 * A 1 3 * A 2 1 * A 3 2
     - A 0 0 * A 1 3 * A 2 2 * A 3 1
     - A 0 1 * A 1 0 * A 2 2 * A 3 3
     + A 0 1 * A 1 0 * A 2 3 * A 3 2
     + A 0 1 * A 1 2 * A 2 0 * A 3 3
     - A 0 1 * A 1 2 * A 2 3 * A 3 0
     - A 0 1 * A 1 3 * A 2 0 * A 3 2
     + A 0 1 * A 1 3 * A 2 2 * A 3 0
     + A 0 2 * A 1 0 * A 2 1 * A 3 3
     - A 0 2 * A 1 0 * A 2 3 * A 3 1
     - A 0 2 * A 1 1 * A 2 0 * A 3 3
     + A 0 2 * A 1 1 * A 2 3 * A 3 0
     + A 0 2 * A 1 3 * A 2 0 * A 3 1
     - A 0 2 * A 1 3 * A 2 1 * A 3 0
     - A 0 3 * A 1 0 * A 2 1 * A 3 2
     + A 0 3 * A 1 0 * A 2 2 * A 3 1
     + A 0 3 * A 1 1 * A 2 0 * A 3 2
     - A 0 3 * A 1 1 * A 2 2 * A 3 0
     - A 0 3 * A 1 2 * A 2 0 * A 3 1
     + A 0 3 * A 1 2 * A 2 1 * A 3 0 := by
  rw [Matrix.det_succ_row_zero]
  have hj00 : (0 : Fin 4).succAbove (0 : Fin 3) = 1 := by decide +kernel
  have hj01 : (0 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide +kernel
  have hj02 : (0 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide +kernel
  have hj10 : (1 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide +kernel
  have hj11 : (1 : Fin 4).succAbove (1 : Fin 3) = 2 := by decide +kernel
  have hj12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide +kernel
  have hj20 : (2 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide +kernel
  have hj21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide +kernel
  have hj22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide +kernel
  have hj30 : (3 : Fin 4).succAbove (0 : Fin 3) = 0 := by decide +kernel
  have hj31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide +kernel
  have hj32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide +kernel
  have hs0 : Fin.succ (0 : Fin 3) = (1 : Fin 4) := by decide +kernel
  have hs1 : Fin.succ (1 : Fin 3) = (2 : Fin 4) := by decide +kernel
  have hs2 : Fin.succ (2 : Fin 3) = (3 : Fin 4) := by decide +kernel
  simp only [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.val_succ, Fin.val_eq_zero,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hj00, hj01, hj02, hj10, hj11, hj12, hj20, hj21, hj22, hj30, hj31, hj32, hs0, hs1, hs2]
  ring

def mixed4 (Y : Fin 4 → Matrix (Fin 4) (Fin 4) R) : R :=
    mixedProduct (fun s => Y s 0 0) (fun s => Y s 1 1) (fun s => Y s 2 2) (fun s => Y s 3 3)
     - mixedProduct (fun s => Y s 0 0) (fun s => Y s 1 1) (fun s => Y s 2 3) (fun s => Y s 3 2)
     - mixedProduct (fun s => Y s 0 0) (fun s => Y s 1 2) (fun s => Y s 2 1) (fun s => Y s 3 3)
     + mixedProduct (fun s => Y s 0 0) (fun s => Y s 1 2) (fun s => Y s 2 3) (fun s => Y s 3 1)
     + mixedProduct (fun s => Y s 0 0) (fun s => Y s 1 3) (fun s => Y s 2 1) (fun s => Y s 3 2)
     - mixedProduct (fun s => Y s 0 0) (fun s => Y s 1 3) (fun s => Y s 2 2) (fun s => Y s 3 1)
     - mixedProduct (fun s => Y s 0 1) (fun s => Y s 1 0) (fun s => Y s 2 2) (fun s => Y s 3 3)
     + mixedProduct (fun s => Y s 0 1) (fun s => Y s 1 0) (fun s => Y s 2 3) (fun s => Y s 3 2)
     + mixedProduct (fun s => Y s 0 1) (fun s => Y s 1 2) (fun s => Y s 2 0) (fun s => Y s 3 3)
     - mixedProduct (fun s => Y s 0 1) (fun s => Y s 1 2) (fun s => Y s 2 3) (fun s => Y s 3 0)
     - mixedProduct (fun s => Y s 0 1) (fun s => Y s 1 3) (fun s => Y s 2 0) (fun s => Y s 3 2)
     + mixedProduct (fun s => Y s 0 1) (fun s => Y s 1 3) (fun s => Y s 2 2) (fun s => Y s 3 0)
     + mixedProduct (fun s => Y s 0 2) (fun s => Y s 1 0) (fun s => Y s 2 1) (fun s => Y s 3 3)
     - mixedProduct (fun s => Y s 0 2) (fun s => Y s 1 0) (fun s => Y s 2 3) (fun s => Y s 3 1)
     - mixedProduct (fun s => Y s 0 2) (fun s => Y s 1 1) (fun s => Y s 2 0) (fun s => Y s 3 3)
     + mixedProduct (fun s => Y s 0 2) (fun s => Y s 1 1) (fun s => Y s 2 3) (fun s => Y s 3 0)
     + mixedProduct (fun s => Y s 0 2) (fun s => Y s 1 3) (fun s => Y s 2 0) (fun s => Y s 3 1)
     - mixedProduct (fun s => Y s 0 2) (fun s => Y s 1 3) (fun s => Y s 2 1) (fun s => Y s 3 0)
     - mixedProduct (fun s => Y s 0 3) (fun s => Y s 1 0) (fun s => Y s 2 1) (fun s => Y s 3 2)
     + mixedProduct (fun s => Y s 0 3) (fun s => Y s 1 0) (fun s => Y s 2 2) (fun s => Y s 3 1)
     + mixedProduct (fun s => Y s 0 3) (fun s => Y s 1 1) (fun s => Y s 2 0) (fun s => Y s 3 2)
     - mixedProduct (fun s => Y s 0 3) (fun s => Y s 1 1) (fun s => Y s 2 2) (fun s => Y s 3 0)
     - mixedProduct (fun s => Y s 0 3) (fun s => Y s 1 2) (fun s => Y s 2 0) (fun s => Y s 3 1)
     + mixedProduct (fun s => Y s 0 3) (fun s => Y s 1 2) (fun s => Y s 2 1) (fun s => Y s 3 0)

theorem coeff_det4 (Y : Fin 4 → Matrix (Fin 4) (Fin 4) R) :
    coef squarefree Y Finset.univ = mixed4 Y := by
  unfold coef mixed4
  rw [det4_formula]
  simp only [pencil_entry, MvPolynomial.coeff_add, MvPolynomial.coeff_sub,
    coeff_lin_product]

theorem mixedProduct_smul (z : R) (a b c d : Fin 4 → R) :
    mixedProduct (fun s => z*a s) (fun s => z*b s)
      (fun s => z*c s) (fun s => z*d s) = z^4 * mixedProduct a b c d := by
  unfold mixedProduct
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  split_ifs <;> ring

theorem mixed4_smul (z : R) (Y : Fin 4 → Matrix (Fin 4) (Fin 4) R) :
    mixed4 (fun s => z • Y s) = z^4 * mixed4 Y := by
  unfold mixed4
  simp only [Matrix.smul_apply, smul_eq_mul, mixedProduct_smul]
  ring

end

def labels (c : Fin 2) : Fin 4 → Fin 48 :=
  if c = 0 then ![3,24,27,39] else ![11,14,31,37]

def mixedProductNum (a b c d : Fin 4 → Coeffs) : Coeffs :=
  sumCoeffs 4 (fun i => sumCoeffs 4 (fun j => sumCoeffs 4 (fun k =>
    sumCoeffs 4 (fun l => if distinct i j k l then
      mul (mul (mul (a i) (b j)) (c k)) (d l) else []))))

theorem mixedProductNum_eval {K : Type*} [CommRing K] (t : K)
    (a b c d : Fin 4 → Coeffs) :
    Brent.Paper2.Early.RationalFamilies.eval t (mixedProductNum a b c d) =
      mixedProduct (fun i => Brent.Paper2.Early.RationalFamilies.eval t (a i)) (fun i => Brent.Paper2.Early.RationalFamilies.eval t (b i))
        (fun i => Brent.Paper2.Early.RationalFamilies.eval t (c i)) (fun i => Brent.Paper2.Early.RationalFamilies.eval t (d i)) := by
  simp only [mixedProductNum, mixedProduct, eval_sumCoeffs]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro l hl
  split_ifs <;> simp [eval_mul,Brent.Paper2.Early.RationalFamilies.eval]

def mixedNum (c : Fin 2) (m : Fin 3) : Coeffs :=
  add (sub (sub (add (add (sub (sub (add (add (sub (sub (add (add (sub (sub (add (add (sub (sub (add (add (sub (sub (mixedProductNum (fun s => cyclicFactor family m 0 0 (labels c s)) (fun s => cyclicFactor family m 1 1 (labels c s)) (fun s => cyclicFactor family m 2 2 (labels c s)) (fun s => cyclicFactor family m 3 3 (labels c s))) (mixedProductNum (fun s => cyclicFactor family m 0 0 (labels c s)) (fun s => cyclicFactor family m 1 1 (labels c s)) (fun s => cyclicFactor family m 2 3 (labels c s)) (fun s => cyclicFactor family m 3 2 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 0 (labels c s)) (fun s => cyclicFactor family m 1 2 (labels c s)) (fun s => cyclicFactor family m 2 1 (labels c s)) (fun s => cyclicFactor family m 3 3 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 0 (labels c s)) (fun s => cyclicFactor family m 1 2 (labels c s)) (fun s => cyclicFactor family m 2 3 (labels c s)) (fun s => cyclicFactor family m 3 1 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 0 (labels c s)) (fun s => cyclicFactor family m 1 3 (labels c s)) (fun s => cyclicFactor family m 2 1 (labels c s)) (fun s => cyclicFactor family m 3 2 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 0 (labels c s)) (fun s => cyclicFactor family m 1 3 (labels c s)) (fun s => cyclicFactor family m 2 2 (labels c s)) (fun s => cyclicFactor family m 3 1 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 1 (labels c s)) (fun s => cyclicFactor family m 1 0 (labels c s)) (fun s => cyclicFactor family m 2 2 (labels c s)) (fun s => cyclicFactor family m 3 3 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 1 (labels c s)) (fun s => cyclicFactor family m 1 0 (labels c s)) (fun s => cyclicFactor family m 2 3 (labels c s)) (fun s => cyclicFactor family m 3 2 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 1 (labels c s)) (fun s => cyclicFactor family m 1 2 (labels c s)) (fun s => cyclicFactor family m 2 0 (labels c s)) (fun s => cyclicFactor family m 3 3 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 1 (labels c s)) (fun s => cyclicFactor family m 1 2 (labels c s)) (fun s => cyclicFactor family m 2 3 (labels c s)) (fun s => cyclicFactor family m 3 0 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 1 (labels c s)) (fun s => cyclicFactor family m 1 3 (labels c s)) (fun s => cyclicFactor family m 2 0 (labels c s)) (fun s => cyclicFactor family m 3 2 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 1 (labels c s)) (fun s => cyclicFactor family m 1 3 (labels c s)) (fun s => cyclicFactor family m 2 2 (labels c s)) (fun s => cyclicFactor family m 3 0 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 2 (labels c s)) (fun s => cyclicFactor family m 1 0 (labels c s)) (fun s => cyclicFactor family m 2 1 (labels c s)) (fun s => cyclicFactor family m 3 3 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 2 (labels c s)) (fun s => cyclicFactor family m 1 0 (labels c s)) (fun s => cyclicFactor family m 2 3 (labels c s)) (fun s => cyclicFactor family m 3 1 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 2 (labels c s)) (fun s => cyclicFactor family m 1 1 (labels c s)) (fun s => cyclicFactor family m 2 0 (labels c s)) (fun s => cyclicFactor family m 3 3 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 2 (labels c s)) (fun s => cyclicFactor family m 1 1 (labels c s)) (fun s => cyclicFactor family m 2 3 (labels c s)) (fun s => cyclicFactor family m 3 0 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 2 (labels c s)) (fun s => cyclicFactor family m 1 3 (labels c s)) (fun s => cyclicFactor family m 2 0 (labels c s)) (fun s => cyclicFactor family m 3 1 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 2 (labels c s)) (fun s => cyclicFactor family m 1 3 (labels c s)) (fun s => cyclicFactor family m 2 1 (labels c s)) (fun s => cyclicFactor family m 3 0 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 3 (labels c s)) (fun s => cyclicFactor family m 1 0 (labels c s)) (fun s => cyclicFactor family m 2 1 (labels c s)) (fun s => cyclicFactor family m 3 2 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 3 (labels c s)) (fun s => cyclicFactor family m 1 0 (labels c s)) (fun s => cyclicFactor family m 2 2 (labels c s)) (fun s => cyclicFactor family m 3 1 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 3 (labels c s)) (fun s => cyclicFactor family m 1 1 (labels c s)) (fun s => cyclicFactor family m 2 0 (labels c s)) (fun s => cyclicFactor family m 3 2 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 3 (labels c s)) (fun s => cyclicFactor family m 1 1 (labels c s)) (fun s => cyclicFactor family m 2 2 (labels c s)) (fun s => cyclicFactor family m 3 0 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 3 (labels c s)) (fun s => cyclicFactor family m 1 2 (labels c s)) (fun s => cyclicFactor family m 2 0 (labels c s)) (fun s => cyclicFactor family m 3 1 (labels c s)))) (mixedProductNum (fun s => cyclicFactor family m 0 3 (labels c s)) (fun s => cyclicFactor family m 1 2 (labels c s)) (fun s => cyclicFactor family m 2 1 (labels c s)) (fun s => cyclicFactor family m 3 0 (labels c s)))

theorem mixedNum_eval {K : Type*} [CommRing K] (t : K) (c : Fin 2) (m : Fin 3) :
    Brent.Paper2.Early.RationalFamilies.eval t (mixedNum c m) =
      mixed4 (fun s => pEval t (fun i j => cyclicFactor family m i j (labels c s))) := by
  simp only [mixedNum, mixed4, eval_add, eval_sub, mixedProductNum_eval, pEval]

def certificate (c : Fin 2) (m : Fin 3) : Coeffs :=
  if c = 0 then
    (![Brent.Paper2.Early.FamilyDegeneration.monomial 4 (-131072), Brent.Paper2.Early.FamilyDegeneration.monomial 4 16384, Brent.Paper2.Early.FamilyDegeneration.monomial 2 (-64)] :
      Fin 3 → Coeffs) m
  else
    (![Brent.Paper2.Early.FamilyDegeneration.monomial 4 131072, Brent.Paper2.Early.FamilyDegeneration.monomial 5 (-262144), Brent.Paper2.Early.FamilyDegeneration.monomial 5 (-1024)] :
      Fin 3 → Coeffs) m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem modeChecks (c : Fin 2) (m : Fin 3) :
    equalCheck (mixedNum c m) (certificate c m) = true := by
  fin_cases c <;> fin_cases m <;> decide +kernel

def table {K : Type*} [Field K] (t : K) (c : Fin 2) (s : Fin 4) (m : Fin 3) :
    Matrix (Fin 4) (Fin 4) K := cyclicPoint family t (labels c s) m

theorem modeIdentity {K : Type*} [Field K] (t : K) (c : Fin 2) (m : Fin 3)
    (hd : Brent.Paper2.Early.RationalFamilies.eval t family.den ≠ 0) :
    (Brent.Paper2.Early.RationalFamilies.eval t family.den)^4 * coef squarefree (fun s => table t c s m) Finset.univ =
      Brent.Paper2.Early.RationalFamilies.eval t (certificate c m) := by
  have h := equal_sound t _ _ (modeChecks c m)
  rw [mixedNum_eval] at h
  have e : (fun s => pEval t (fun i j => cyclicFactor family m i j (labels c s))) =
      (fun s => Brent.Paper2.Early.RationalFamilies.eval t family.den • table t c s m) := by
    funext s
    exact numerator_matrix family t (labels c s) m hd
  rw [e,mixed4_smul,← coeff_det4] at h
  exact h

theorem productIdentity {K : Type*} [Field K] (t : K) (c : Fin 2)
    (hd : Brent.Paper2.Early.RationalFamilies.eval t family.den ≠ 0) :
    (Brent.Paper2.Early.RationalFamilies.eval t family.den)^12 * invariant squarefree Finset.univ (table t c) =
      Brent.Paper2.Early.RationalFamilies.eval t (certificate c 0) * Brent.Paper2.Early.RationalFamilies.eval t (certificate c 1) * Brent.Paper2.Early.RationalFamilies.eval t (certificate c 2) := by
  rw [invariant, Fin.prod_univ_three]
  rw [← modeIdentity t c 0 hd, ← modeIdentity t c 1 hd, ← modeIdentity t c 2 hd]
  ring

theorem endpoint_zero {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (h2 : (2 : K) ≠ 0) :
    invariant squarefree Finset.univ (table t 0) = 2/t^2 := by
  have hd := denominator_ne t ht h2
  apply mul_left_cancel₀ (pow_ne_zero 12 hd)
  rw [productIdentity t 0 hd]
  change Brent.Paper2.Early.RationalFamilies.eval t (Brent.Paper2.Early.FamilyDegeneration.monomial 4 (-131072)) * Brent.Paper2.Early.RationalFamilies.eval t (Brent.Paper2.Early.FamilyDegeneration.monomial 4 16384) *
    Brent.Paper2.Early.RationalFamilies.eval t (Brent.Paper2.Early.FamilyDegeneration.monomial 2 (-64)) = (Brent.Paper2.Early.RationalFamilies.eval t [0,8])^12 * (2/t^2)
  simp only [eval_monomial, Brent.Paper2.Early.RationalFamilies.eval, Int.cast_zero, Int.cast_ofNat, Int.cast_neg,
    mul_zero, add_zero, zero_add]
  field_simp [ht] <;> ring

theorem endpoint_infinity {K : Type*} [Field K] (t : K) (ht : t ≠ 0) (h2 : (2 : K) ≠ 0) :
    invariant squarefree Finset.univ (table t 1) = 512*t^2 := by
  have hd := denominator_ne t ht h2
  apply mul_left_cancel₀ (pow_ne_zero 12 hd)
  rw [productIdentity t 1 hd]
  change Brent.Paper2.Early.RationalFamilies.eval t (Brent.Paper2.Early.FamilyDegeneration.monomial 4 131072) * Brent.Paper2.Early.RationalFamilies.eval t (Brent.Paper2.Early.FamilyDegeneration.monomial 5 (-262144)) *
    Brent.Paper2.Early.RationalFamilies.eval t (Brent.Paper2.Early.FamilyDegeneration.monomial 5 (-1024)) = (Brent.Paper2.Early.RationalFamilies.eval t [0,8])^12 * (512*t^2)
  simp only [eval_monomial, Brent.Paper2.Early.RationalFamilies.eval, Int.cast_zero, Int.cast_ofNat, Int.cast_neg,
    mul_zero, add_zero, zero_add]
  ring

/-- The same actual invariant under every allowed connected gauge.
The four labels are distinct; the restricted term index is Fin 4. -/
theorem endpoint_action {K : Type*} [Field K] (t : K) (c : Fin 2)
    (G : Fin 3 → (Matrix (Fin 4) (Fin 4) K)ˣ) (l : Fin 48 → Fin 3 → K)
    (hl : ∀ s, ∏ m, l s m = 1) :
    invariant squarefree Finset.univ
      (Brent.Paper2.Early.Invariants.act G (fun s => l (labels c s)) (table t c)) =
    invariant squarefree Finset.univ (table t c) :=
  invariant_act G (fun s => l (labels c s)) (fun s => hl (labels c s))
    squarefree Finset.univ (table t c)

end Brent.Paper2.Early.FamilyDegeneration.EndpointDeterminants
