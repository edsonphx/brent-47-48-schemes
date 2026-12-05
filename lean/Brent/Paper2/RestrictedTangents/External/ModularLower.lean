import Brent.Paper2.RestrictedTangents.External.GaugeSpan
import Brent.Paper2.RestrictedTangents.External.ProjectionClosure

/-! From the full modular Brent kernel to the small-support obstruction.
Normalization removes only genuine summand rescalings and preserves
stationarity on any fixed set of terms. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent
open scoped BigOperators

abbrev Ambient := Fin 2304 → F3

def stationary (F : Finset (Fin 48)) (v : Ambient) : Prop :=
  ∀ x : Fin 2304, coordinateTerm x ∈ F → v x = 0

def stationarySpace (F : Finset (Fin 48)) : Submodule F3 Ambient where
  carrier := {v | stationary F v}
  zero_mem' := by intro x _; rfl
  add_mem' := by
    intro v w hv hw x hx
    change v x + w x = 0
    rw [hv x hx,hw x hx,add_zero]
  smul_mem' := by
    intro c v hv x hx
    change c * v x = 0
    rw [hv x hx,mul_zero]

def actualKernel (p : IntPoint) : Submodule F3 Ambient :=
  LinearMap.ker ((ambientJacobian p).map (Int.castRingHom F3)).mulVecLin

noncomputable def knownScalingCore (p : IntPoint) (g : Gauge) :
    Submodule F3 Ambient :=
  Submodule.span F3 (Set.range (scalingVector p g)) ⊔
    (actualKernel p ⊓ stationarySpace externalTerms)

def scalePart (p : IntPoint) (g : Gauge) (v : Ambient) : Ambient :=
  ∑ z : ScalingIndex, v (gaugeCoord g z) • scalingVector p g z

def normalized (p : IntPoint) (g : Gauge) (v : Ambient) : Ambient :=
  v - scalePart p g v

theorem coordinateTerm_binding :
    ∀ x : Fin 2304, ((variableNumber 48).symm x).1 = coordinateTerm x := by
  decide +kernel

theorem gaugeCoord_term (g : Gauge) (z : ScalingIndex) :
    coordinateTerm (gaugeCoord g z) = z.1 := by
  rw [← coordinateTerm_binding,gaugeCoord,Equiv.symm_apply_apply]

theorem scaling_support (p : IntPoint) (g : Gauge) (z : ScalingIndex)
    (x : Fin 2304) (hx : coordinateTerm x ≠ z.1) :
    scalingVector p g z x = 0 := by
  rw [← coordinateTerm_binding] at hx
  unfold scalingVector rawScaling
  rcases he : (variableNumber 48).symm x with ⟨s,m,a⟩
  simp only [he] at hx
  simp [hx]

theorem scalePart_in_span (p : IntPoint) (g : Gauge) (v : Ambient) :
    scalePart p g v ∈ Submodule.span F3 (Set.range (scalingVector p g)) := by
  apply Submodule.sum_mem
  intro z _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)

theorem scalePart_in_kernel (p : IntPoint) (g : Gauge) (v : Ambient) :
    scalePart p g v ∈ actualKernel p := by
  apply Submodule.sum_mem
  intro z _
  exact Submodule.smul_mem _ _ (scaling_mem_kernel p g z)

theorem normalized_in_kernel (p : IntPoint) (g : Gauge) (v : Ambient)
    (hv : v ∈ actualKernel p) : normalized p g v ∈ actualKernel p :=
  Submodule.sub_mem _ hv (scalePart_in_kernel p g v)

theorem normalized_gauge (p : IntPoint) (g : Gauge)
    (hg : ∀ z, gaugeFactor p g z ≠ 0) (v : Ambient) (z : ScalingIndex) :
    normalized p g v (gaugeCoord g z) = 0 := by
  simp [normalized,scalePart,scaling_pivot p g hg,mul_ite,
    Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem scalePart_stationary (p : IntPoint) (g : Gauge) (v : Ambient)
    (F : Finset (Fin 48)) (hv : stationary F v) :
    stationary F (scalePart p g v) := by
  intro x hx
  simp only [scalePart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z.1 ∈ F
  · rw [hv _ (by simpa [gaugeCoord_term] using hz),zero_mul]
  · have hne : coordinateTerm x ≠ z.1 := by
      intro he
      exact hz (he ▸ hx)
    rw [scaling_support p g z x hne,mul_zero]

theorem normalized_stationary (p : IntPoint) (g : Gauge) (v : Ambient)
    (F : Finset (Fin 48)) (hv : stationary F v) :
    stationary F (normalized p g v) := by
  intro x hx
  change v x - scalePart p g v x = 0
  rw [hv x hx,scalePart_stationary p g v F hv x hx,sub_zero]

theorem gauge_fixed_expand (p : IntPoint) (g : Gauge) (B : Basis55)
    (hg : ∀ z, gaugeFactor p g z ≠ 0)
    (hb : ∀ i z, basisVector B i (gaugeCoord g z) = 0)
    (hspan : Submodule.span F3 (Set.range (fullVector p g B)) = actualKernel p)
    (v : Ambient) (hv : v ∈ actualKernel p)
    (hzero : ∀ z, v (gaugeCoord g z) = 0) :
    ∃ a : Fin 55 → F3, v = expand B a := by
  let N : Matrix (Fin 2304) FullIndex F3 := fun x i => fullVector p g B i x
  have hrange : LinearMap.range N.mulVecLin = actualKernel p := by
    rw [Matrix.range_mulVecLin]
    exact hspan
  have hmem : v ∈ LinearMap.range N.mulVecLin := by rwa [hrange]
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp hmem
  have hscale (z : ScalingIndex) : c (Sum.inl z) = 0 := by
    have h := congrFun hc (gaugeCoord g z)
    change (∑ i : FullIndex, fullVector p g B i (gaugeCoord g z) * c i) =
      v (gaugeCoord g z) at h
    rw [Fintype.sum_sum_type] at h
    simpa [fullVector,scaling_pivot p g hg,hb,hzero,ite_mul,
      Finset.sum_ite_eq',Finset.sum_ite_eq] using h
  refine ⟨fun i => c (Sum.inr i),?_⟩
  funext x
  have h := congrFun hc x
  change (∑ i : FullIndex, fullVector p g B i x * c i) = v x at h
  rw [Fintype.sum_sum_type] at h
  simpa [fullVector,hscale,expand,basisVector] using h.symm

theorem stationary_in_known (p : IntPoint) (g : Gauge) (B : Basis55)
    (hg : ∀ z, gaugeFactor p g z ≠ 0)
    (hb : ∀ i z, basisVector B i (gaugeCoord g z) = 0)
    (hspan : Submodule.span F3 (Set.range (fullVector p g B)) = actualKernel p)
    (hcover : ∀ (i : Fin 4) (F : Finset (Fin 48)), F ∈ quartets i →
      ∀ a : Fin 55 → F3, stationary F (expand B a) →
        stationary externalTerms (expand B a))
    (v : Ambient) (hv : v ∈ actualKernel p)
    (i : Fin 4) (F : Finset (Fin 48)) (hF : F ∈ quartets i)
    (hstat : stationary F v) :
    v ∈ knownScalingCore p g := by
  let u := normalized p g v
  have hu : u ∈ actualKernel p := normalized_in_kernel p g v hv
  obtain ⟨a,ha⟩ := gauge_fixed_expand p g B hg hb hspan u hu
    (normalized_gauge p g hg v)
  have hstatU : stationary F u := normalized_stationary p g v F hstat
  have hUext : stationary externalTerms u := by
    rw [ha] at hstatU ⊢
    exact hcover i F hF a hstatU
  have hs : scalePart p g v ∈ knownScalingCore p g :=
    le_sup_left (scalePart_in_span p g v)
  have hc : u ∈ knownScalingCore p g :=
    le_sup_right (show u ∈ actualKernel p ⊓ stationarySpace externalTerms from ⟨hu,hUext⟩)
  have hsum := Submodule.add_mem _ hs hc
  have he : scalePart p g v + u = v := by
    dsimp [u,normalized]
    abel
  rwa [he] at hsum

def numberedSupport (v : Ambient) : Finset (Fin 48) :=
  externalTerms.filter fun s => ∃ x : Fin 2304, coordinateTerm x = s ∧ v x ≠ 0

theorem numberedSupport_subset (v : Ambient) :
    numberedSupport v ⊆ externalTerms := Finset.filter_subset _ _

theorem support_stationary (v : Ambient) (F : Finset (Fin 48))
    (hF : F ⊆ externalTerms \ numberedSupport v) : stationary F v := by
  intro x hx
  have h := Finset.mem_sdiff.mp (hF hx)
  by_contra hn
  exact h.2 (Finset.mem_filter.mpr ⟨h.1,⟨x,rfl,hn⟩⟩)

theorem modular_support_lower (p : IntPoint) (g : Gauge) (B : Basis55)
    (hg : ∀ z, gaugeFactor p g z ≠ 0)
    (hb : ∀ i z, basisVector B i (gaugeCoord g z) = 0)
    (hspan : Submodule.span F3 (Set.range (fullVector p g B)) = actualKernel p)
    (hcover : ∀ (i : Fin 4) (F : Finset (Fin 48)), F ∈ quartets i →
      ∀ a : Fin 55 → F3, stationary F (expand B a) →
        stationary externalTerms (expand B a))
    (v : Ambient) (hv : v ∈ actualKernel p)
    (hn : v ∉ knownScalingCore p g) : 16 ≤ (numberedSupport v).card := by
  apply support_lower_bound numberedSupport
    (fun v => v ∈ knownScalingCore p g) (fun v => v ∈ actualKernel p)
    numberedSupport_subset _ v hv hn
  intro w hw i F hF hstat
  exact stationary_in_known p g B hg hb hspan hcover w hw i F hF
    (support_stationary w F hstat)

end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.modular_support_lower
