import Brent.Paper2.RestrictedTangents.External.RationalMinimum
import Mathlib.Algebra.Polynomial.Roots

/-! Openness of the stationary-quartet injectivity certificates along the
original LWH parameter curve. These are existence arguments for maximal
minors, not new determinant computations. Every certified quartet at
a fixed mark uses the same gauge as that mark. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

abbrev ConstraintRows := Fin 4096 ⊕ Fin 2304

def rawJacobian {R : Type*} [CommRing R] (t : R) :
    Matrix (Fin 4096) (Fin 2304) R :=
  fun e x =>
    let abc := equationNumber.symm e
    (rawPoint t).jacobianColumn ((variableNumber 48).symm x)
      abc.1 abc.2.1 abc.2.2

def rawConstrained {R : Type*} [CommRing R] (t : R) (g : Gauge)
    (F : Finset Terms) : Matrix ConstraintRows (Fin 2304) R := by
  classical
  exact fun e x => match e with
    | .inl k => rawJacobian t k x
    | .inr y => if constrained g F y ∧ y = x then 1 else 0

theorem rawPoint_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) : (rawPoint t).map f = rawPoint (f t) := by
  apply point_eq <;> intro s a <;>
    simp only [Decomposition.map,rawPoint,RestrictedDimensions.eval_hom]

theorem rawJacobian_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) :
    (rawJacobian t).map f = rawJacobian (f t) := by
  ext e x
  rcases hx : (variableNumber 48).symm x with ⟨s,m,a⟩
  rcases he : equationNumber.symm e with ⟨b,c,d⟩
  have h := rawPoint_map f t
  change f ((rawPoint t).jacobianColumn ((variableNumber 48).symm x)
    (equationNumber.symm e).1 (equationNumber.symm e).2.1
    (equationNumber.symm e).2.2) = _
  cases m <;>
    simp [rawJacobian,hx,he,Decomposition.jacobianColumn_eq,← h,
      Decomposition.map,apply_ite f]

theorem rawConstrained_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (g : Gauge) (F : Finset Terms) :
    (rawConstrained t g F).map f = rawConstrained (f t) g F := by
  classical
  ext e x
  cases e with
  | inl k =>
    exact congrFun (congrFun (rawJacobian_map f t) k) x
  | inr y =>
    by_cases h : constrained g F y ∧ y = x <;>
      simp [rawConstrained,h]

def curveKernel (t : Rat) : Submodule Rat (Numbered Rat) :=
  LinearMap.ker (differential (point Lwh.family t) ∘ₗ unnumberRat)

def unpackRat (v : Numbered Rat) : Dec Rat where
  u s a := v (variableNumber 48 (s,.u,a))
  v s a := v (variableNumber 48 (s,.v,a))
  w s a := v (variableNumber 48 (s,.w,a))

theorem unpackRat_coordinates (v : Numbered Rat) :
    (unpackRat v).coordinates = unnumberRat v := by
  funext x
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

theorem rawJacobian_action (t : Rat) (v : Numbered Rat) (e : E) :
    (rawJacobian t).mulVecLin v (equationNumber e) =
      (rawPoint t).jacobianEntry (unpackRat v) e.1 e.2.1 e.2.2 := by
  change (∑ x : Fin 2304, rawJacobian t (equationNumber e) x * v x) = _
  rw [← (variableNumber 48).sum_comp
    (fun x : Fin 2304 => rawJacobian t (equationNumber e) x * v x)]
  rw [Decomposition.jacobianEntry_eq_sum]
  simp only [rawJacobian,Equiv.symm_apply_apply,unpackRat_coordinates]
  apply Finset.sum_congr rfl
  intro x _
  change _ * v (variableNumber 48 x) = v (variableNumber 48 x) * _
  exact mul_comm _ _

theorem rawConstrained_left (t : Rat) (g : Gauge) (F : Finset Terms)
    (v : Numbered Rat) (e : Fin 4096) :
    (rawConstrained t g F).mulVecLin v (.inl e) =
      (rawJacobian t).mulVecLin v e := rfl

theorem rawConstrained_right (t : Rat) (g : Gauge) (F : Finset Terms)
    (v : Numbered Rat) (x : Fin 2304) :
    (rawConstrained t g F).mulVecLin v (.inr x) =
      if constrained g F x then v x else 0 := by
  classical
  by_cases h : constrained g F x <;>
    simp [rawConstrained,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,h,
      ite_mul,Finset.sum_ite_eq',Finset.sum_ite_eq]

/-- Denominator clearing works for every direction, not only the affine witness. -/
theorem raw_direction_scale (t : Rat) (hd : eval t Lwh.family.den ≠ 0)
    (v : Dec Rat) (a b c : Entry) :
    (rawPoint t).jacobianEntry v a b c =
      (eval t Lwh.family.den)^2 * (point Lwh.family t).jacobianEntry v a b c := by
  unfold Decomposition.jacobianEntry
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [rawPoint,point]
  field_simp [hd] <;> ring

theorem rawKernel_actual (t : Rat) (hd : eval t Lwh.family.den ≠ 0)
    (v : Numbered Rat) :
    v ∈ LinearMap.ker (rawJacobian t).mulVecLin ↔ v ∈ curveKernel t := by
  simp only [curveKernel,LinearMap.mem_ker,LinearMap.comp_apply]
  constructor
  · intro h
    funext e
    have he := congrFun h (equationNumber e)
    rw [rawJacobian_action,raw_direction_scale t hd,Pi.zero_apply] at he
    have hz := (mul_eq_zero.mp he).resolve_left (pow_ne_zero 2 hd)
    rw [Decomposition.jacobianEntry_eq_sum,unpackRat_coordinates] at hz
    change (∑ x, (point Lwh.family t).jacobianColumn x e.1 e.2.1 e.2.2 *
      unnumberRat v x) = 0
    simpa only [mul_comm] using hz
  · intro h
    funext k
    obtain ⟨e,rfl⟩ := equationNumber.surjective k
    rw [rawJacobian_action,raw_direction_scale t hd,Pi.zero_apply]
    have he := congrFun h e
    change (∑ x, (point Lwh.family t).jacobianColumn x e.1 e.2.1 e.2.2 *
      unnumberRat v x) = 0 at he
    rw [Decomposition.jacobianEntry_eq_sum,unpackRat_coordinates]
    simp_rw [mul_comm (unnumberRat v _)]
    rw [he,mul_zero]

theorem rawConstrained_kernel (t : Rat) (hd : eval t Lwh.family.den ≠ 0)
    (g : Gauge) (F : Finset Terms) (v : Numbered Rat) :
    v ∈ LinearMap.ker (rawConstrained t g F).mulVecLin ↔
      v ∈ curveKernel t ∧ ∀ x, constrained g F x → v x = 0 := by
  classical
  rw [← rawKernel_actual t hd]
  simp only [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · funext e
      simpa only [rawConstrained_left,Pi.zero_apply] using congrFun h (Sum.inl e)
    · intro x hx
      simpa only [rawConstrained_right,if_pos hx,Pi.zero_apply] using
        congrFun h (Sum.inr x)
  · rintro ⟨hJ,hx⟩
    funext e
    cases e with
    | inl k => simpa only [rawConstrained_left,Pi.zero_apply] using congrFun hJ k
    | inr x =>
      rw [rawConstrained_right,Pi.zero_apply]
      by_cases h : constrained g F x
      · rw [if_pos h,hx x h]
      · rw [if_neg h]

theorem marked_raw_injective (i : Fin 2) (j : Fin 4) (q : Fin 18)
    (v : Numbered Rat) (hv : v ∈ LinearMap.ker
      (rawConstrained (RestrictedDimensions.specialParameter i : Rat) (markGauge i)
        (quartetAt j q)).mulVecLin) : v = 0 := by
  have hd : eval (RestrictedDimensions.specialParameter i : Rat) Lwh.family.den ≠ 0 := by
    fin_cases i <;> decide +kernel
  obtain ⟨hJ,hc⟩ := (rawConstrained_kernel _ hd _ _ v).mp hv
  have hF : quartetAt j q ∈ quartets j := by
    rw [← quartet_list j]
    exact List.mem_ofFn.mpr ⟨q,rfl⟩
  exact rational_quartet_injective i j _ hF v hJ hc

/-- An abstract full-column minor test. No entry of the large
determinant needs to be evaluated: existence is sufficient. -/
theorem full_column_rank_of_zero_kernel {m : Type*} [Fintype m]
    (A : Matrix m (Fin 2304) Rat)
    (h : ∀ v ∈ LinearMap.ker A.mulVecLin, v = 0) : 2304 ≤ A.rank := by
  have hk : LinearMap.ker A.mulVecLin = ⊥ := by
    apply le_antisymm
    · intro v hv
      exact (Submodule.mem_bot Rat).mpr (h v hv)
    · exact bot_le
  have hr := A.mulVecLin.finrank_range_add_finrank_ker
  rw [hk,finrank_bot,add_zero] at hr
  simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using hr.ge

theorem zero_kernel_of_full_column_rank {m : Type*} [Fintype m]
    (A : Matrix m (Fin 2304) Rat) (h : 2304 ≤ A.rank)
    (v : Numbered Rat) (hv : v ∈ LinearMap.ker A.mulVecLin) : v = 0 := by
  have hr : A.rank + Module.finrank Rat (LinearMap.ker A.mulVecLin) = 2304 := by
    simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
      A.mulVecLin.finrank_range_add_finrank_ker
  have hz : Module.finrank Rat (LinearMap.ker A.mulVecLin) = 0 := by omega
  have hb : LinearMap.ker A.mulVecLin = ⊥ := by
    symm
    apply Submodule.eq_of_le_of_finrank_le bot_le
    rw [finrank_bot,hz]
  rw [hb] at hv
  exact (Submodule.mem_bot Rat).mp hv

def quartPolynomial (i : Fin 2) (j : Fin 4) (q : Fin 18)
    (a : Fin 2304 → ConstraintRows) (b : Fin 2304 → Fin 2304) :
    Polynomial Rat :=
  ((rawConstrained (Polynomial.X : Polynomial Rat) (markGauge i)
    (quartetAt j q)).submatrix a b).det

theorem quartPolynomial_eval (i : Fin 2) (j : Fin 4) (q : Fin 18)
    (a : Fin 2304 → ConstraintRows) (b : Fin 2304 → Fin 2304) (t : Rat) :
    (quartPolynomial i j q a b).eval t =
      ((rawConstrained t (markGauge i) (quartetAt j q)).submatrix a b).det := by
  let f := Polynomial.evalRingHom t
  change f ((rawConstrained (Polynomial.X : Polynomial Rat) (markGauge i)
    (quartetAt j q)).submatrix a b).det = _
  rw [RingHom.map_det]
  have h := rawConstrained_map f (Polynomial.X : Polynomial Rat)
    (markGauge i) (quartetAt j q)
  have he : ((rawConstrained (Polynomial.X : Polynomial Rat) (markGauge i)
      (quartetAt j q)).submatrix a b).map f =
      (rawConstrained t (markGauge i) (quartetAt j q)).submatrix a b := by
    ext k l
    have hh := congrFun (congrFun h (a k)) (b l)
    simpa [f] using hh
  exact congrArg Matrix.det he

theorem quartPolynomial_exists (i : Fin 2) (j : Fin 4) (q : Fin 18) :
    ∃ P : Polynomial Rat, P.eval (RestrictedDimensions.specialParameter i) ≠ 0 ∧
      ∀ t : Rat, P.eval t ≠ 0 →
        ∀ v ∈ LinearMap.ker (rawConstrained t (markGauge i)
          (quartetAt j q)).mulVecLin, v = 0 := by
  classical
  let A := rawConstrained (RestrictedDimensions.specialParameter i : Rat)
    (markGauge i) (quartetAt j q)
  obtain ⟨a,b,hab⟩ := Census.Minors.exists_minor_ne_zero A
    (n:=2304) (full_column_rank_of_zero_kernel A (marked_raw_injective i j q))
  refine ⟨quartPolynomial i j q a b,?_,?_⟩
  · rwa [quartPolynomial_eval]
  · intro t ht v hv
    rw [quartPolynomial_eval] at ht
    apply zero_kernel_of_full_column_rank _ _ v hv
    by_contra hn
    exact ht (Census.Minors.det_submatrix_eq_zero _ a b (by omega))

/-- A single principal open neighborhood of each mark on which every
quartet obstruction remains injective. The product is symbolic; no
large determinant is expanded by the kernel. -/
theorem stationary_quartets_open (i : Fin 2) :
    ∃ P : Polynomial Rat, P.eval (RestrictedDimensions.specialParameter i) ≠ 0 ∧
      {t : Rat | P.eval t = 0}.Finite ∧
      ∀ t : Rat, P.eval t ≠ 0 → eval t Lwh.family.den ≠ 0 →
        ∀ (j : Fin 4) (F : Finset Terms), F ∈ quartets j →
        ∀ v ∈ curveKernel t, (∀ x, constrained (markGauge i) F x → v x = 0) →
          v = 0 := by
  classical
  choose P hmark hgood using quartPolynomial_exists i
  let Q : Polynomial Rat := ∏ j : Fin 4, ∏ q : Fin 18, P j q
  have he (t : Rat) : Q.eval t =
      ∏ j : Fin 4, ∏ q : Fin 18, (P j q).eval t := by
    simp only [Q,Polynomial.eval_prod]
  have hQ : Q.eval (RestrictedDimensions.specialParameter i) ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr (fun j _ =>
      Finset.prod_ne_zero_iff.mpr (fun q _ => hmark j q))
  have hne : Q ≠ 0 := fun h => hQ (by rw [h,Polynomial.eval_zero])
  refine ⟨Q,hQ,?_,?_⟩
  · simpa only [Polynomial.IsRoot] using Polynomial.finite_setOf_isRoot hne
  · intro t ht hd j F hF v hv hz
    obtain ⟨q,rfl⟩ := exists_quartet_index j F hF
    rw [he] at ht
    have hj := Finset.prod_ne_zero_iff.mp ht j (Finset.mem_univ j)
    have hq := Finset.prod_ne_zero_iff.mp hj q (Finset.mem_univ q)
    exact hgood j q t hq v ((rawConstrained_kernel t hd _ _ v).mpr ⟨hv,hz⟩)

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.rawConstrained_kernel
#print axioms Brent.Paper2.RestrictedTangents.External.stationary_quartets_open
