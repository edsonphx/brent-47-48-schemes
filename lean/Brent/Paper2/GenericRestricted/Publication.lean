import Brent.Paper2.GenericRestricted.ScalingDirections

/-! Item 24, publication interface: the dimension is the Krull dimension
of RESTRICTED_DIMENSIONS's original fixed-partial-tensor local ring, not the rank of
a sampled Jacobian or the dimension of a formal surrogate. -/
namespace Brent.Paper2.GenericRestricted
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

variable {K : Type} [Field K]

/-- Actual local dimension bounded by 576 minus the actual restricted rank. -/
theorem local_dimension_bound (p : Decomposition K (Fin 4) (Fin 12)) :
    ringKrullDim (RestrictedDimensions.RestrictedLocalRing p) ≤
      ((576 - (RestrictedDimensions.restrictedJacobian p).rank : Nat) : WithBot ℕ∞) := by
  have h := RestrictedDimensions.restrictedLocalDimension_le p
  have hrank : Module.finrank K (Submodule.span K (Set.range
      (fun x : RestrictedDimensions.RestrictedVariable => fun e : EquationIndex (Fin 4) =>
        p.jacobianColumn x e.1 e.2.1 e.2.2))) = (RestrictedDimensions.restrictedJacobian p).rank :=
    (Matrix.rank_eq_finrank_span_cols (RestrictedDimensions.restrictedJacobian p)).symm
  rwa [RestrictedDimensions.restricted_variable_count,hrank] at h

/-- Full algebraic scaling rank and a 552-rank minor establish the
actual dimension, exact Jacobian rank, and regularity. -/
theorem exact_of_rank_and_pivots (p : Decomposition K (Fin 4) (Fin 12))
    (uPick vPick : Fin 12 → Entry)
    (hu : ∀ s, p.u s (uPick s) ≠ 0)
    (hv : ∀ s, p.v s (vPick s) ≠ 0)
    (hr : 552 ≤ (RestrictedDimensions.restrictedJacobian p).rank) :
    (RestrictedDimensions.restrictedJacobian p).rank = 552 ∧
    ringKrullDim (RestrictedDimensions.RestrictedLocalRing p) = 24 ∧
    IsRegularLocalRing (RestrictedDimensions.RestrictedLocalRing p) := by
  have hl := scaling_dimension_lower p uPick vPick hu hv
  have hb := local_dimension_bound p
  have he : (RestrictedDimensions.restrictedJacobian p).rank = 552 :=
    le_antisymm (scaling_rank_upper p uPick vPick hu hv) hr
  refine ⟨he,le_antisymm ?_ hl,?_⟩
  · rw [he] at hb
    exact hb
  · apply RestrictedDimensions.restrictedLocalRing_regular
    have hrank : Module.finrank K (Submodule.span K (Set.range
        (fun x : RestrictedDimensions.RestrictedVariable => fun e : EquationIndex (Fin 4) =>
          p.jacobianColumn x e.1 e.2.1 e.2.2))) = (RestrictedDimensions.restrictedJacobian p).rank :=
      (Matrix.rank_eq_finrank_span_cols (RestrictedDimensions.restrictedJacobian p)).symm
    rw [RestrictedDimensions.restricted_variable_count,hrank,he]
    exact hl

/-- Pointwise conclusion on the explicit nonempty principal open. -/
theorem generic_exact (i j : Fin 4) (t : K) (h : GoodParameter i j t) :
    (point (chart j) t).Solves ∧
    (RestrictedDimensions.restrictedJacobian (restrictedPoint i j t)).rank = 552 ∧
    ringKrullDim (RestrictedDimensions.RestrictedLocalRing (restrictedPoint i j t)) = 24 ∧
    IsRegularLocalRing (RestrictedDimensions.RestrictedLocalRing (restrictedPoint i j t)) := by
  refine ⟨chart_solves j t (good_components i j t h).1,?_⟩
  exact exact_of_rank_and_pivots (restrictedPoint i j t)
    (fun s => pivotEntry j 0 (support i s))
    (fun s => pivotEntry j 1 (support i s))
    (generic_u_ne i j t h) (generic_v_ne i j t h) (generic_rank_ge i j t h)

theorem generic_local_dimension24 (i j : Fin 4) (t : K) (h : GoodParameter i j t) :
    ringKrullDim (RestrictedDimensions.RestrictedLocalRing
      (RestrictedDimensions.restrict i (point (chart j) t))) = 24 := by
  rw [← restrictedPoint_binding]
  exact (generic_exact i j t h).2.2.1

/-- A single concrete statement covering all twelve ordered
off-diagonal pairs over every characteristic-zero field. The exceptional
set is finite and the displayed polynomial does not vanish at h=1. -/
theorem sequential_generic_dimension24 [CharZero K]
    (i j : Fin 4) (hij : i ≠ j) :
    ∃ P : Polynomial K, P.eval 1 ≠ 0 ∧
      {t : K | P.eval t = 0}.Finite ∧
      ∀ t : K, P.eval t ≠ 0 →
        eval t (chart j).den ≠ 0 ∧
        (point (chart j) t).Solves ∧
        (RestrictedDimensions.restrictedJacobian (RestrictedDimensions.restrict i (point (chart j) t))).rank = 552 ∧
        ringKrullDim (RestrictedDimensions.RestrictedLocalRing
          (RestrictedDimensions.restrict i (point (chart j) t))) = 24 ∧
        IsRegularLocalRing (RestrictedDimensions.RestrictedLocalRing
          (RestrictedDimensions.restrict i (point (chart j) t))) := by
  refine ⟨genericPolynomial i j,generic_at_one i j hij,?_,?_⟩
  · simpa [GoodParameter] using (exceptional_finite (K:=K) i j hij)
  · intro t ht
    have hg : GoodParameter i j t := ht
    rw [← restrictedPoint_binding]
    exact ⟨(good_components i j t hg).1,generic_exact i j t hg⟩

/-- The sufficient exceptional polynomial for all twelve pairs at once.
Diagonal entries are intentionally excluded. -/
def commonPolynomial : Polynomial K :=
  ∏ i : Fin 4, ∏ j : Fin 4,
    if i = j then 1 else genericPolynomial i j

theorem eval_commonPolynomial (t : K) :
    (commonPolynomial (K:=K)).eval t =
      ∏ i : Fin 4, ∏ j : Fin 4,
        if i = j then 1 else (genericPolynomial i j).eval t := by
  simp only [commonPolynomial,Polynomial.eval_prod,apply_ite,Polynomial.eval_one]

theorem common_at_one [CharZero K] :
    (commonPolynomial (K:=K)).eval 1 ≠ 0 := by
  rw [eval_commonPolynomial]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  by_cases h : i=j
  · simp [h]
  · simpa [h] using generic_at_one (K:=K) i j h

theorem common_generic_dimension24 (t : K)
    (ht : (commonPolynomial (K:=K)).eval t ≠ 0)
    (i j : Fin 4) (hij : i ≠ j) :
    ringKrullDim (RestrictedDimensions.RestrictedLocalRing
      (RestrictedDimensions.restrict i (point (chart j) t))) = 24 := by
  rw [eval_commonPolynomial] at ht
  have hi := Finset.prod_ne_zero_iff.mp ht i (Finset.mem_univ i)
  have hj := Finset.prod_ne_zero_iff.mp hi j (Finset.mem_univ j)
  apply generic_local_dimension24 i j t
  simpa [GoodParameter,hij] using hj

end
end Brent.Paper2.GenericRestricted
