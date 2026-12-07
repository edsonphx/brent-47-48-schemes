import Brent.Paper2.GenericRestricted.ScalingFamily

/-! Exact tangent witnesses for the same algebraic rescaling family.
The 24 independent derivative rows are explicitly in the kernel of
the actual restricted Jacobian. The rank upper bound and the separate
Krull-dimension lower bound therefore have independent arguments. -/
namespace Brent.Paper2.GenericRestricted
open Brent Brent.Paper2.GermFamily Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

variable {k : Type} [Field k]

def scalingDirection (p : Decomposition k (Fin 4) (Fin 12)) (r : Fin 24) :
    Decomposition k (Fin 4) (Fin 12) where
  u s a := if scaleIndex (s,0) = r then p.u s a else 0
  v s a := if scaleIndex (s,1) = r then p.v s a else 0
  w s a := -(if scaleIndex (s,0) = r then p.w s a else 0) -
    (if scaleIndex (s,1) = r then p.w s a else 0)

theorem germJet_unitAt (r q : Fin 24) :
    germJet k 24 r (unitAt k q : Germ k 24) =
      1 + (if q = r then (DualNumber.eps : DualNumber k) else 0) := by
  rw [unitAt_val,map_add,map_one,germJet_param]

theorem germJet_unitAt_inv (r q : Fin 24) :
    germJet k 24 r (↑((unitAt k q)⁻¹) : Germ k 24) =
      1 - (if q = r then (DualNumber.eps : DualNumber k) else 0) := by
  let d : DualNumber k := if q = r then DualNumber.eps else 0
  let z := germJet k 24 r (↑((unitAt k q)⁻¹) : Germ k 24)
  have hd : d*d = 0 := by
    by_cases h : q=r <;> simp [d,h,DualNumber.eps_mul_eps]
  have hprod : (1+d)*(1-d)=1 := by
    rw [show (1+d)*(1-d)=1-d*d by ring,hd,sub_zero]
  have hunit : z*(1+d)=1 := by
    change z*(1+(if q=r then (DualNumber.eps : DualNumber k) else 0))=1
    rw [← germJet_unitAt r q]
    dsimp [z]
    rw [← map_mul]
    simp
  change z=1-d
  calc
    z = z*((1+d)*(1-d)) := by rw [hprod,mul_one]
    _ = (z*(1+d))*(1-d) := by rw [mul_assoc]
    _ = 1-d := by rw [hunit,one_mul]

theorem derivative_w (p : Decomposition k (Fin 4) (Fin 12))
    (r : Fin 24) (s : Fin 12) (a : Entry) :
    RestrictedDimensions.restrictedDerivative (scaleFamily p) r (s,.w,a) =
      (scalingDirection p r).w s a := by
  change (germJet k 24 r
      ((↑((unitAt k (scaleIndex (s,0)))⁻¹) : Germ k 24) *
       (↑((unitAt k (scaleIndex (s,1)))⁻¹) : Germ k 24) *
       algebraMap k (Germ k 24) (p.w s a))).snd = _
  rw [map_mul,map_mul,germJet_unitAt_inv,germJet_unitAt_inv,germJet_algebraMap_k]
  by_cases h0 : scaleIndex (s,0)=r <;> by_cases h1 : scaleIndex (s,1)=r <;>
    simp [scalingDirection,h0,h1,TrivSqZeroExt.algebraMap_eq_inl,DualNumber.eps] <;> ring

theorem derivative_binding (p : Decomposition k (Fin 4) (Fin 12)) (r : Fin 24) :
    (RestrictedDimensions.restrictedDerivative (scaleFamily p)).row r =
      (scalingDirection p r).coordinates := by
  funext x
  rcases x with ⟨s,m,a⟩
  cases m with
  | u => exact derivative_u p r s a
  | v => exact derivative_v p r s a
  | w => exact derivative_w p r s a

/-- Each rescaling direction kills every individual restricted tensor
equation, without assuming the partial tensor is matrix multiplication. -/
theorem scalingDirection_tensor_zero (p : Decomposition k (Fin 4) (Fin 12))
    (r : Fin 24) (a b c : Entry) :
    p.jacobianEntry (scalingDirection p r) a b c = 0 := by
  unfold Decomposition.jacobianEntry
  apply Finset.sum_eq_zero
  intro s _
  by_cases h0 : scaleIndex (s,0)=r <;> by_cases h1 : scaleIndex (s,1)=r <;>
    simp [scalingDirection,h0,h1] <;> ring

theorem scalingDirection_kernel (p : Decomposition k (Fin 4) (Fin 12))
    (r : Fin 24) :
    (RestrictedDimensions.restrictedJacobian p).mulVec (scalingDirection p r).coordinates=0 := by
  funext e
  have h := scalingDirection_tensor_zero p r e.1 e.2.1 e.2.2
  rw [Decomposition.jacobianEntry_eq_sum] at h
  simpa [RestrictedDimensions.restrictedJacobian,Matrix.mulVec,dotProduct,mul_comm] using h

theorem scalingDirections_independent (p : Decomposition k (Fin 4) (Fin 12))
    (uPick vPick : Fin 12 → Entry)
    (hu : ∀ s, p.u s (uPick s) ≠ 0) (hv : ∀ s, p.v s (vPick s) ≠ 0) :
    LinearIndependent k (fun r : Fin 24 => (scalingDirection p r).coordinates) := by
  have he : (RestrictedDimensions.restrictedDerivative (scaleFamily p)).row =
      (fun r : Fin 24 => (scalingDirection p r).coordinates) :=
    funext (derivative_binding p)
  rw [← he]
  exact scaling_independent p uPick vPick hu hv

/-- The independent kernel directions alone give rank <= 552. This
does not use the actual local dimension, which is proved separately. -/
theorem scaling_rank_upper (p : Decomposition k (Fin 4) (Fin 12))
    (uPick vPick : Fin 12 → Entry)
    (hu : ∀ s, p.u s (uPick s) ≠ 0) (hv : ∀ s, p.v s (vPick s) ≠ 0) :
    (RestrictedDimensions.restrictedJacobian p).rank ≤ 552 := by
  let J := RestrictedDimensions.restrictedJacobian p
  let v : Fin 24 → V → k := fun r => (scalingDirection p r).coordinates
  have hli : LinearIndependent k v := scalingDirections_independent p uPick vPick hu hv
  have hs : Submodule.span k (Set.range v) ≤ LinearMap.ker J.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply LinearMap.mem_ker.mpr
    exact scalingDirection_kernel p r
  have hk : 24 ≤ Module.finrank k (LinearMap.ker J.mulVecLin) := by
    have hdim : Module.finrank k (Submodule.span k (Set.range v))=24 := by
      rw [finrank_span_eq_card hli,Fintype.card_fin]
    rw [← hdim]
    exact Submodule.finrank_mono hs
  have hdim : J.rank+Module.finrank k (LinearMap.ker J.mulVecLin)=576 := by
    have h := LinearMap.finrank_range_add_finrank_ker J.mulVecLin
    simpa only [Matrix.rank,Module.finrank_pi,RestrictedDimensions.restricted_variable_count] using h
  change J.rank ≤ 552
  omega

end
end Brent.Paper2.GenericRestricted
