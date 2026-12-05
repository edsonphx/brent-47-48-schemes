import Brent.Paper2.RestrictedTangents.External.BasisBinding

/-! Restore the 96 genuine term-rescaling directions to the 55
gauge-fixed tangent vectors. The selected nonzero factor entries
are a coordinate gauge, not additional Brent equations. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent Brent.Paper2.Early.RationalFamilies
open scoped BigOperators

abbrev ScalingIndex := Fin 48 × Fin 2
abbrev Gauge := Fin 48 → Fin 2 → Fin 16
abbrev FullIndex := ScalingIndex ⊕ Fin 55

def gaugeCoord (g : Gauge) (z : ScalingIndex) : Fin 2304 :=
  variableNumber 48 (z.1, if z.2 = 0 then .u else .v,
    finProdFinEquiv.symm (g z.1 z.2))

def gaugeFactor (p : IntPoint) (g : Gauge) (z : ScalingIndex) : F3 :=
  if z.2 = 0 then (p.u z.1 (finProdFinEquiv.symm (g z.1 z.2)) : F3)
  else (p.v z.1 (finProdFinEquiv.symm (g z.1 z.2)) : F3)

def rawScaling (p : IntPoint) (z : ScalingIndex) (x : Fin 2304) : F3 :=
  let (s,m,a) := (variableNumber 48).symm x
  if s = z.1 then
    match m with
    | .u => if z.2 = 0 then (p.u s a : F3) else 0
    | .v => if z.2 = 1 then (p.v s a : F3) else 0
    | .w => -(p.w s a : F3)
  else 0

def scalingVector (p : IntPoint) (g : Gauge) (z : ScalingIndex)
    (x : Fin 2304) : F3 :=
  rawScaling p z x / gaugeFactor p g z

theorem scaling_pivot (p : IntPoint) (g : Gauge)
    (hg : ∀ z, gaugeFactor p g z ≠ 0) (z z' : ScalingIndex) :
    scalingVector p g z (gaugeCoord g z') = if z = z' then 1 else 0 := by
  have hu (s : Fin 48) : (p.u s (finProdFinEquiv.symm (g s 0)) : F3) ≠ 0 := by
    simpa [gaugeFactor] using hg (s,0)
  have hv (s : Fin 48) : (p.v s (finProdFinEquiv.symm (g s 1)) : F3) ≠ 0 := by
    simpa [gaugeFactor] using hg (s,1)
  rcases z with ⟨s,m⟩
  rcases z' with ⟨t,n⟩
  fin_cases m <;> fin_cases n <;>
    by_cases h : s=t <;>
    simp [scalingVector,rawScaling,gaugeCoord,gaugeFactor,h,eq_comm,hu,hv]

theorem scaling_mem_kernel (p : IntPoint) (g : Gauge) (z : ScalingIndex) :
    scalingVector p g z ∈ LinearMap.ker
      ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin := by
  rw [LinearMap.mem_ker]
  funext e
  obtain ⟨abc,rfl⟩ := equationNumber.surjective e
  rw [contraction_actual]
  unfold contraction
  apply Finset.sum_eq_zero
  intro s _
  by_cases h : s=z.1
  · rcases z with ⟨t,m⟩
    change s=t at h
    subst s
    fin_cases m <;>
      simp [scalingVector,rawScaling,equationCoefficient,equationCoordinate,
        div_eq_mul_inv] <;> ring
  · simp [scalingVector,rawScaling,h]

def fullVector (p : IntPoint) (g : Gauge) (B : Basis55) :
    FullIndex → Fin 2304 → F3
  | .inl z => scalingVector p g z
  | .inr i => basisVector B i

theorem full_independent (p : IntPoint) (g : Gauge) (B : Basis55)
    (hg : ∀ z, gaugeFactor p g z ≠ 0)
    (hb : ∀ i z, basisVector B i (gaugeCoord g z) = 0)
    (hB : LinearIndependent F3 (basisVector B)) :
    LinearIndependent F3 (fullVector p g B) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hscale : ∀ z : ScalingIndex, c (Sum.inl z) = 0 := by
    intro z
    have he := congrArg (fun v : Fin 2304 → F3 => v (gaugeCoord g z)) hc
    simp only [Fintype.sum_sum_type,Pi.add_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,fullVector,scaling_pivot p g hg,
      hb,mul_zero,Finset.sum_const_zero,add_zero,Pi.zero_apply,
      mul_ite,mul_one,Finset.sum_ite_eq',Finset.sum_ite_eq,
      Finset.mem_univ,if_true] at he
    exact he
  have hzero : (∑ j : Fin 55, c (Sum.inr j) • basisVector B j) = 0 := by
    simpa [Fintype.sum_sum_type,fullVector,hscale] using hc
  cases i with
  | inl z => exact hscale z
  | inr j => exact Fintype.linearIndependent_iff.mp hB _ hzero j

theorem full_span (p : IntPoint) (g : Gauge) (B : Basis55)
    (hg : ∀ z, gaugeFactor p g z ≠ 0)
    (hb : ∀ i z, basisVector B i (gaugeCoord g z) = 0)
    (hB : LinearIndependent F3 (basisVector B))
    (hK : ∀ i, basisVector B i ∈ LinearMap.ker
      ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin)
    (hr : 2153 ≤ ((ambientJacobian p).map (Int.castRingHom F3)).rank) :
    Submodule.span F3 (Set.range (fullVector p g B)) =
      LinearMap.ker ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl z => exact scaling_mem_kernel p g z
    | inr j => exact hK j
  · rw [finrank_span_eq_card (full_independent p g B hg hb hB)]
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have h : ((ambientJacobian p).map (Int.castRingHom F3)).rank +
        Module.finrank F3 (LinearMap.ker
          ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin) = 2304 := by
      simpa only [Matrix.rank,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] using
        ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin.finrank_range_add_finrank_ker
    omega

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.full_span
