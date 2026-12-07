import Brent.Paper2.GenericRestricted.Certificates.S1C2
import Brent.Paper2.GenericRestricted.Certificates.S1C3
import Brent.Paper2.GenericRestricted.Certificates.S1C4
import Brent.Paper2.GenericRestricted.Certificates.S2C1
import Brent.Paper2.GenericRestricted.Certificates.S2C3
import Brent.Paper2.GenericRestricted.Certificates.S2C4
import Brent.Paper2.GenericRestricted.Certificates.S3C1
import Brent.Paper2.GenericRestricted.Certificates.S3C2
import Brent.Paper2.GenericRestricted.Certificates.S3C4
import Brent.Paper2.GenericRestricted.Certificates.S4C1
import Brent.Paper2.GenericRestricted.Certificates.S4C2
import Brent.Paper2.GenericRestricted.Certificates.S4C3
import Brent.Paper2.RestrictedDimensions.RestrictedScheme
import Mathlib.Algebra.Polynomial.Roots

/-! All twelve source-bound modular witnesses are transferred to the
actual normalized restricted Jacobians, over every characteristic-zero
field. The exceptional polynomial is explicit and its nonvanishing is
proved at h=1. The exact rank-drop locus is separately characterized by
all maximal-rank minors, not identified with the possibly larger zero
set of a selected witness. -/
namespace Brent.Paper2.GenericRestricted
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

def selectedCols (i j : Fin 4) : Fin 552 → Fin 576 :=
  match i.val, j.val with
  | 0, 1 => S1C2.cols
  | 0, 2 => S1C3.cols
  | 0, 3 => S1C4.cols
  | 1, 0 => S2C1.cols
  | 1, 2 => S2C3.cols
  | 1, 3 => S2C4.cols
  | 2, 0 => S3C1.cols
  | 2, 1 => S3C2.cols
  | 2, 3 => S3C4.cols
  | 3, 0 => S4C1.cols
  | 3, 1 => S4C2.cols
  | 3, 2 => S4C3.cols
  | _, _ => fun _ => 0

def selectedEqs (i j : Fin 4) : Fin 552 → Fin 4096 :=
  match i.val, j.val with
  | 0, 1 => S1C2.eqs
  | 0, 2 => S1C3.eqs
  | 0, 3 => S1C4.eqs
  | 1, 0 => S2C1.eqs
  | 1, 2 => S2C3.eqs
  | 1, 3 => S2C4.eqs
  | 2, 0 => S3C1.eqs
  | 2, 1 => S3C2.eqs
  | 2, 3 => S3C4.eqs
  | 3, 0 => S4C1.eqs
  | 3, 1 => S4C2.eqs
  | 3, 2 => S4C3.eqs
  | _, _ => fun _ => 0

theorem selected_sample_det (i j : Fin 4) (hij : i ≠ j) :
    (minor i j (1 : F) (selectedCols i j) (selectedEqs i j)).det ≠ 0 := by
  fin_cases i <;> fin_cases j <;> try (exact (hij rfl).elim)
  · exact S1C2.sample_det
  · exact S1C3.sample_det
  · exact S1C4.sample_det
  · exact S2C1.sample_det
  · exact S2C3.sample_det
  · exact S2C4.sample_det
  · exact S3C1.sample_det
  · exact S3C2.sample_det
  · exact S3C4.sample_det
  · exact S4C1.sample_det
  · exact S4C2.sample_det
  · exact S4C3.sample_det

/-- The active coordinates coincide with RESTRICTED_DIMENSIONS's actual partial-tensor
fiber, rather than with the full multiplication tensor in 12 terms. -/
theorem support_binding (i : Fin 4) : support i = RestrictedDimensions.active i := rfl

theorem restrictedPoint_binding {K : Type*} [Field K] (i j : Fin 4) (t : K) :
    restrictedPoint i j t = RestrictedDimensions.restrict i (point (chart j) t) := rfl

theorem chart_solves {K : Type*} [Field K] (j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) : (point (chart j) t).Solves := by
  fin_cases j
  · exact Chart1.solves t hd
  · exact Chart2.solves t hd
  · exact Chart3.solves t hd
  · exact Chart4.solves t hd

theorem jac_rank_actual {K : Type*} [Field K]
    (p : Decomposition K (Fin 4) (Fin 12)) :
    (jac p).rank = (RestrictedDimensions.restrictedJacobian p).rank := by
  change ((RestrictedDimensions.restrictedJacobian p).transpose.submatrix
    (variableNumber 12).symm equationNumber.symm).rank = _
  rw [Matrix.rank_submatrix, Matrix.rank_transpose]

theorem numerator_u {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) (s : Fin 12) (a : Entry) :
    (numerator i j t).u s a = eval t (chart j).den * (restrictedPoint i j t).u s a := by
  change eval t ((chart j).u a (support i s)) =
    eval t (chart j).den * (eval t ((chart j).u a (support i s)) / eval t (chart j).den)
  field_simp [hd]

theorem numerator_v {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) (s : Fin 12) (a : Entry) :
    (numerator i j t).v s a = eval t (chart j).den * (restrictedPoint i j t).v s a := by
  change eval t ((chart j).v a (support i s)) =
    eval t (chart j).den * (eval t ((chart j).v a (support i s)) / eval t (chart j).den)
  field_simp [hd]

theorem numerator_w {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) (s : Fin 12) (a : Entry) :
    (numerator i j t).w s a = eval t (chart j).den * (restrictedPoint i j t).w s a := by
  change eval t ((chart j).w a (support i s)) =
    eval t (chart j).den * (eval t ((chart j).w a (support i s)) / eval t (chart j).den)
  field_simp [hd]

theorem jac_normalization {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) :
    jac (numerator i j t) = (eval t (chart j).den)^2 • jac (restrictedPoint i j t) := by
  ext x e
  let v := (variableNumber 12).symm x
  let abc := equationNumber.symm e
  change (numerator i j t).jacobianColumn v abc.1 abc.2.1 abc.2.2 =
    (eval t (chart j).den)^2 * (restrictedPoint i j t).jacobianColumn v abc.1 abc.2.1 abc.2.2
  rcases v with ⟨s,m,a⟩
  rcases abc with ⟨b,c,d⟩
  cases m with
  | u => by_cases h : a=b <;>
      simp [Decomposition.jacobianColumn_eq,h,numerator_v i j t hd,numerator_w i j t hd] <;> ring
  | v => by_cases h : a=c <;>
      simp [Decomposition.jacobianColumn_eq,h,numerator_u i j t hd,numerator_w i j t hd] <;> ring
  | w => by_cases h : a=d <;>
      simp [Decomposition.jacobianColumn_eq,h,numerator_u i j t hd,numerator_v i j t hd] <;> ring

theorem rank_smul_nonzero {K : Type*} [Field K] {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n K) (c : K) (hc : c ≠ 0) :
    (c • A).rank = A.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have he (i : m) : (c • A).row i = c • A.row i := by
    funext j
    rfl
  have hs : Submodule.span K (Set.range (c • A).row) =
      Submodule.span K (Set.range A.row) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      rw [he]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have h := Submodule.smul_mem (Submodule.span K (Set.range (c • A).row))
        c⁻¹ (Submodule.subset_span ⟨i,rfl⟩)
      simpa only [he,smul_smul,inv_mul_cancel₀ hc,one_smul] using h
  rw [hs]

theorem numerator_rank_actual {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) :
    (jac (numerator i j t)).rank =
      (RestrictedDimensions.restrictedJacobian (restrictedPoint i j t)).rank := by
  rw [jac_normalization i j t hd, rank_smul_nonzero _ _ (pow_ne_zero 2 hd),
    jac_rank_actual]

theorem actual_rank_ge_of_minor {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0)
    (h : (minor i j t (selectedCols i j) (selectedEqs i j)).det ≠ 0) :
    552 ≤ (RestrictedDimensions.restrictedJacobian (restrictedPoint i j t)).rank := by
  rw [← numerator_rank_actual i j t hd]
  exact numerator_rank_ge i j t _ _ h

/-- The intrinsic rank-drop locus on the domain where the chart is defined. -/
theorem rank_drop_iff_all_minors {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (hd : eval t (chart j).den ≠ 0) :
    (RestrictedDimensions.restrictedJacobian (restrictedPoint i j t)).rank < 552 ↔
      ∀ (a : Fin 552 → Fin 576) (b : Fin 552 → Fin 4096),
        (minor i j t a b).det = 0 := by
  rw [← numerator_rank_actual i j t hd]
  have h := Census.Minors.rank_le_iff_minors (jac (numerator i j t)) 551
  exact (show (jac (numerator i j t)).rank < 552 ↔
    (jac (numerator i j t)).rank ≤ 551 by omega).trans h

def coeffPoly {K : Type*} [Field K] (q : Coeffs) : Polynomial K :=
  eval (Polynomial.X : Polynomial K) q

theorem eval_coeffPoly {K : Type*} [Field K] (q : Coeffs) (t : K) :
    (coeffPoly (K:=K) q).eval t = eval t q := by
  change Polynomial.evalRingHom t (eval (Polynomial.X : Polynomial K) q) = _
  rw [eval_map]
  simp

theorem eval_one_ne_zero_of_mod101 {K : Type*} [Field K] [CharZero K]
    (q : Coeffs) (h : eval (1 : F) q ≠ 0) : eval (1 : K) q ≠ 0 := by
  have hz : eval (1 : Int) q ≠ 0 := by
    intro hz
    have hm := eval_map (Int.castRingHom F) (1 : Int) q
    rw [hz, map_zero, map_one] at hm
    exact h hm.symm
  have hm := eval_map (Int.castRingHom K) (1 : Int) q
  rw [map_one] at hm
  rw [← hm]
  exact_mod_cast hz

def pivotCoeffs (j : Fin 4) (m : Fin 3) (s : Fin 48) : Coeffs :=
  ![(chart j).u (pivotEntry j 0 s) s,
    (chart j).v (pivotEntry j 1 s) s,
    (chart j).w (pivotEntry j 2 s) s] m

theorem pivot_sample_ne (j : Fin 4) (m : Fin 3) (s : Fin 48) :
    eval (1 : F) (pivotCoeffs j m s) ≠ 0 := by
  fin_cases m
  · change eval (1 : F) ((chart j).u (pivotEntry j 0 s) s) ≠ 0
    rw [← sample_u]
    exact sample_factorPivot j 0 s
  · change eval (1 : F) ((chart j).v (pivotEntry j 1 s) s) ≠ 0
    rw [← sample_v]
    exact sample_factorPivot j 1 s
  · change eval (1 : F) ((chart j).w (pivotEntry j 2 s) s) ≠ 0
    rw [← sample_w]
    exact sample_factorPivot j 2 s

/-- A sufficient exceptional polynomial: denominator, certified minor,
and the chosen nonzero coordinates of all 144 factors. Its zero set
can be larger than the intrinsic rank-drop locus. -/
def genericPolynomial {K : Type*} [Field K] (i j : Fin 4) : Polynomial K :=
  coeffPoly (chart j).den *
    minorPolynomial i j (selectedCols i j) (selectedEqs i j) *
    ∏ s : Fin 48, ∏ m : Fin 3, coeffPoly (pivotCoeffs j m s)

theorem eval_genericPolynomial {K : Type*} [Field K] (i j : Fin 4) (t : K) :
    (genericPolynomial i j).eval t =
      eval t (chart j).den *
      (minor i j t (selectedCols i j) (selectedEqs i j)).det *
      ∏ s : Fin 48, ∏ m : Fin 3, eval t (pivotCoeffs j m s) := by
  simp only [genericPolynomial,Polynomial.eval_mul,Polynomial.eval_prod,
    eval_coeffPoly,eval_minorPolynomial]

theorem generic_at_one {K : Type*} [Field K] [CharZero K]
    (i j : Fin 4) (hij : i ≠ j) : (genericPolynomial (K:=K) i j).eval 1 ≠ 0 := by
  rw [eval_genericPolynomial]
  refine mul_ne_zero (mul_ne_zero
    (eval_one_ne_zero_of_mod101 _ (denominator_sample j))
    (minor_charZero_ne_zero_at_one i j _ _ (selected_sample_det i j hij))) ?_
  exact Finset.prod_ne_zero_iff.mpr (fun s _ =>
    Finset.prod_ne_zero_iff.mpr (fun m _ => eval_one_ne_zero_of_mod101 _ (pivot_sample_ne j m s)))

theorem genericPolynomial_ne_zero {K : Type*} [Field K] [CharZero K]
    (i j : Fin 4) (hij : i ≠ j) : genericPolynomial (K:=K) i j ≠ 0 := by
  intro hz
  exact generic_at_one (K:=K) i j hij (by rw [hz,Polynomial.eval_zero])

def GoodParameter {K : Type*} [Field K] (i j : Fin 4) (t : K) : Prop :=
  (genericPolynomial i j).eval t ≠ 0

theorem exceptional_finite {K : Type*} [Field K] [CharZero K]
    (i j : Fin 4) (hij : i ≠ j) : {t : K | ¬ GoodParameter i j t}.Finite := by
  simpa only [GoodParameter,not_ne_iff,Polynomial.IsRoot] using
    (Polynomial.finite_setOf_isRoot (genericPolynomial_ne_zero (K:=K) i j hij))

theorem good_components {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (h : GoodParameter i j t) :
    eval t (chart j).den ≠ 0 ∧
    (minor i j t (selectedCols i j) (selectedEqs i j)).det ≠ 0 ∧
    ∀ s m, eval t (pivotCoeffs j m s) ≠ 0 := by
  unfold GoodParameter at h
  rw [eval_genericPolynomial] at h
  have hab := (mul_ne_zero_iff.mp h).1
  have hprod := (mul_ne_zero_iff.mp h).2
  refine ⟨(mul_ne_zero_iff.mp hab).1,(mul_ne_zero_iff.mp hab).2,?_⟩
  intro s m
  exact Finset.prod_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod s (Finset.mem_univ s))
    m (Finset.mem_univ m)

theorem generic_rank_ge {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (h : GoodParameter i j t) :
    552 ≤ (RestrictedDimensions.restrictedJacobian (restrictedPoint i j t)).rank :=
  actual_rank_ge_of_minor i j t (good_components i j t h).1 (good_components i j t h).2.1

theorem generic_u_ne {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (h : GoodParameter i j t) (s : Fin 12) :
    (restrictedPoint i j t).u s (pivotEntry j 0 (support i s)) ≠ 0 :=
  div_ne_zero ((good_components i j t h).2.2 (support i s) 0) (good_components i j t h).1

theorem generic_v_ne {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (h : GoodParameter i j t) (s : Fin 12) :
    (restrictedPoint i j t).v s (pivotEntry j 1 (support i s)) ≠ 0 :=
  div_ne_zero ((good_components i j t h).2.2 (support i s) 1) (good_components i j t h).1

theorem generic_w_ne {K : Type*} [Field K] (i j : Fin 4) (t : K)
    (h : GoodParameter i j t) (s : Fin 12) :
    (restrictedPoint i j t).w s (pivotEntry j 2 (support i s)) ≠ 0 :=
  div_ne_zero ((good_components i j t h).2.2 (support i s) 2) (good_components i j t h).1

end
end Brent.Paper2.GenericRestricted
