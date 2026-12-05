import Brent.Paper2.GenericRestricted.GenericRank
import Brent.Paper2.RestrictedDimensions.RestrictedGerm
import Brent.Paper2.GermFamily
import Brent.RankCertificate
import Brent.Deformations

/-! The 24 independent rescalings are an algebraic family over the
localization of the polynomial ring in 24 variables at its origin.
Every summand tensor is preserved, not merely its first derivative.
The selected coordinates recover every parameter exactly, and the
actual restricted local ring maps to this 24-dimensional germ. -/
namespace Brent.Paper2.GenericRestricted
open Brent Brent.Paper2.GermFamily Brent.Paper2.Early.RationalFamilies
open scoped BigOperators
noncomputable section

variable {k : Type} [Field k]

def scaleIndex : (Fin 12 × Fin 2) ≃ Fin 24 := finProdFinEquiv

def unitAt (k : Type) [Field k] (r : Fin 24) : (Germ k 24)ˣ :=
  (isUnit_of_residue_ne_zero k 24
    (b:=1+param k 24 r) (by simp)).unit

@[simp] theorem unitAt_val (k : Type) [Field k] (r : Fin 24) :
    (unitAt k r : Germ k 24) = 1 + param k 24 r :=
  (isUnit_of_residue_ne_zero k 24
    (b:=1+param k 24 r) (by simp)).unit_spec

@[simp] theorem unitAt_residue (k : Type) [Field k] (r : Fin 24) :
    Units.map (residue k 24).toMonoidHom (unitAt k r) = 1 := by
  apply Units.ext
  change residue k 24 (unitAt k r : Germ k 24) = 1
  simp

/-- The actual product-one scaling family on the twelve ordered summands.
The variables are the increments of the scaling units at the identity. -/
def scaleFamily (p : Decomposition k (Fin 4) (Fin 12)) :
    Decomposition (Germ k 24) (Fin 4) (Fin 12) :=
  (p.map (algebraMap k (Germ k 24))).rescale
    (fun s => unitAt k (scaleIndex (s,0)))
    (fun s => unitAt k (scaleIndex (s,1)))

theorem scaleFamily_tensor (p : Decomposition k (Fin 4) (Fin 12))
    (a b c : Entry) :
    (scaleFamily p).entry a b c = algebraMap k (Germ k 24) (p.entry a b c) := by
  rw [← Decomposition.entry_map]
  unfold scaleFamily
  apply Finset.sum_congr rfl
  intro s _
  let l := unitAt k (scaleIndex (s,0))
  let m := unitAt k (scaleIndex (s,1))
  let q := p.map (algebraMap k (Germ k 24))
  change (l.val*q.u s a)*(m.val*q.v s b)*(↑(l⁻¹)*↑(m⁻¹)*q.w s c) =
    q.u s a*q.v s b*q.w s c
  calc
    _ = (l.val*↑(l⁻¹))*(m.val*↑(m⁻¹))*(q.u s a*q.v s b*q.w s c) := by ring
    _ = _ := by simp

theorem scaleFamily_map_residue (p : Decomposition k (Fin 4) (Fin 12)) :
    (scaleFamily p).map (residue k 24) = p := by
  rw [scaleFamily, Decomposition.map_rescale]
  apply Decomposition.eq_of_components <;> funext s a <;>
    simp [Decomposition.rescale, Decomposition.map]

theorem scaleFamily_mark (p : Decomposition k (Fin 4) (Fin 12)) (x : V) :
    residue k 24 ((scaleFamily p).coordinates x) = p.coordinates x := by
  have h := congrArg (fun d : Decomposition k (Fin 4) (Fin 12) => d.coordinates x)
    (scaleFamily_map_residue p)
  rcases x with ⟨s,m,a⟩
  cases m <;> exact h

variable (p : Decomposition k (Fin 4) (Fin 12))
variable (uPick vPick : Fin 12 → Entry)

def pickedCoord (r : Fin 24) : V :=
  let z := scaleIndex.symm r
  if z.2 = 0 then (z.1,.u,uPick z.1) else (z.1,.v,vPick z.1)

def pickedValue (r : Fin 24) : k :=
  p.coordinates (pickedCoord uPick vPick r)

theorem pickedValue_ne (hu : ∀ s, p.u s (uPick s) ≠ 0)
    (hv : ∀ s, p.v s (vPick s) ≠ 0) (r : Fin 24) :
    pickedValue p uPick vPick r ≠ 0 := by
  unfold pickedValue pickedCoord
  split_ifs
  · exact hu _
  · exact hv _

theorem derivative_u (r : Fin 24) (s : Fin 12) (a : Entry) :
    RestrictedDimensions.restrictedDerivative (scaleFamily p) r (s,.u,a) =
      if scaleIndex (s,0) = r then p.u s a else 0 := by
  change (germJet k 24 r ((unitAt k (scaleIndex (s,0)) : Germ k 24) *
      algebraMap k (Germ k 24) (p.u s a))).snd = _
  rw [unitAt_val,map_mul,map_add,germJet_param,germJet_algebraMap_k]
  by_cases h : scaleIndex (s,0) = r <;>
    simp [h,TrivSqZeroExt.algebraMap_eq_inl,DualNumber.eps]

theorem derivative_v (r : Fin 24) (s : Fin 12) (a : Entry) :
    RestrictedDimensions.restrictedDerivative (scaleFamily p) r (s,.v,a) =
      if scaleIndex (s,1) = r then p.v s a else 0 := by
  change (germJet k 24 r ((unitAt k (scaleIndex (s,1)) : Germ k 24) *
      algebraMap k (Germ k 24) (p.v s a))).snd = _
  rw [unitAt_val,map_mul,map_add,germJet_param,germJet_algebraMap_k]
  by_cases h : scaleIndex (s,1) = r <;>
    simp [h,TrivSqZeroExt.algebraMap_eq_inl,DualNumber.eps]

theorem derivative_at_pivot (r q : Fin 24) :
    RestrictedDimensions.restrictedDerivative (scaleFamily p) r (pickedCoord uPick vPick q) =
      if q = r then pickedValue p uPick vPick q else 0 := by
  rcases h : scaleIndex.symm q with ⟨s,m⟩
  have hidx : scaleIndex (s,m) = q := by
    rw [← h,Equiv.apply_symm_apply]
  fin_cases m
  · simp [pickedValue,pickedCoord,h,Decomposition.coordinates,derivative_u,hidx]
  · simp [pickedValue,pickedCoord,h,Decomposition.coordinates,derivative_v,hidx]

/-- These are 24 independent actual first derivatives, not a count of
group parameters with an unexamined stabilizer. -/
theorem scaling_independent (hu : ∀ s, p.u s (uPick s) ≠ 0)
    (hv : ∀ s, p.v s (vPick s) ≠ 0) :
    LinearIndependent k (RestrictedDimensions.restrictedDerivative (scaleFamily p)).row := by
  apply Brent.linearIndependent_of_pivots _ (pickedCoord uPick vPick)
  · intro r
    change RestrictedDimensions.restrictedDerivative (scaleFamily p) r (pickedCoord uPick vPick r) ≠ 0
    rw [derivative_at_pivot,if_pos rfl]
    exact pickedValue_ne p uPick vPick hu hv r
  · intro r q hqr
    change RestrictedDimensions.restrictedDerivative (scaleFamily p) r (pickedCoord uPick vPick q) = 0
    rw [derivative_at_pivot,if_neg (ne_of_lt hqr)]

def scalePull : RestrictedDimensions.RestrictedLocalRing p →+* Germ k 24 :=
  RestrictedDimensions.restrictedPull p (scaleFamily p) (scaleFamily_tensor p) (scaleFamily_mark p)

/-- The centered original pivot coordinates recover the individual
algebraic parameters, multiplied by nonzero constants. -/
theorem scalePull_pivot (r : Fin 24) :
    scalePull p (RestrictedDimensions.restrictedCoord p (pickedCoord uPick vPick r)) =
      param k 24 r * algebraMap k (Germ k 24) (pickedValue p uPick vPick r) := by
  unfold scalePull
  rw [RestrictedDimensions.restrictedCoord,RestrictedDimensions.restrictedPull_algebraMap]
  simp only [RestrictedDimensions.restrictedPullQuot,map_sub,RestrictedDimensions.evaluateRestricted_X,
    RestrictedDimensions.evaluateRestricted_C]
  rcases h : scaleIndex.symm r with ⟨s,m⟩
  have hidx : scaleIndex (s,m) = r := by
    rw [← h,Equiv.apply_symm_apply]
  fin_cases m
  · simp [pickedValue,pickedCoord,h,Decomposition.coordinates,scaleFamily,
      Decomposition.rescale,Decomposition.map,hidx] <;> ring
  · simp [pickedValue,pickedCoord,h,Decomposition.coordinates,scaleFamily,
      Decomposition.rescale,Decomposition.map,hidx] <;> ring

/-- A local Krull dimension lower bound from the algebraic germ, using
the exact parameter recovery rather than just an infinitesimal rank. -/
theorem scaling_dimension_lower (hu : ∀ s, p.u s (uPick s) ≠ 0)
    (hv : ∀ s, p.v s (vPick s) ≠ 0) :
    (24 : WithBot ℕ∞) ≤ ringKrullDim (RestrictedDimensions.RestrictedLocalRing p) := by
  let A := RestrictedDimensions.RestrictedLocalRing p
  let B := Germ k 24
  let f := scalePull p
  let mA := IsLocalRing.maximalIdeal A
  let mB := IsLocalRing.maximalIdeal B
  have hmB : mB = Ideal.span (Set.range (param k 24)) := by
    change IsLocalRing.maximalIdeal (Germ k 24) = _
    rw [← Localization.AtPrime.map_eq_maximalIdeal,Ideal.map_span,← Set.range_comp]
    rfl
  have hext : mB ≤ mA.map f := by
    rw [hmB,Ideal.span_le]
    rintro _ ⟨r,rfl⟩
    let c := pickedValue p uPick vPick r
    have hc : c ≠ 0 := pickedValue_ne p uPick vPick hu hv r
    have hx : f (RestrictedDimensions.restrictedCoord p (pickedCoord uPick vPick r)) ∈ mA.map f :=
      Ideal.mem_map_of_mem f (RestrictedDimensions.restrictedCoord_mem p _)
    change scalePull p (RestrictedDimensions.restrictedCoord p (pickedCoord uPick vPick r)) ∈ _ at hx
    rw [scalePull_pivot] at hx
    have hz := Ideal.mul_mem_left (mA.map f) (algebraMap k B c⁻¹) hx
    have he : algebraMap k B c⁻¹ * (param k 24 r * algebraMap k B c) = param k 24 r := by
      calc
        _ = param k 24 r * (algebraMap k B c⁻¹ * algebraMap k B c) := by ring
        _ = _ := by rw [← map_mul,inv_mul_cancel₀ hc,map_one,mul_one]
    exact he ▸ hz
  letI : IsLocalHom f := RestrictedDimensions.restrictedPull_isLocalHom p (scaleFamily p)
    (scaleFamily_tensor p) (scaleFamily_mark p)
  have hdim : ringKrullDim B ≤ ringKrullDim A :=
    ringKrullDim_le_of_maximalIdeal_le f (hext.trans le_sup_left)
  exact (le_ringKrullDim_affineGerm k 24).trans hdim

end
end Brent.Paper2.GenericRestricted
