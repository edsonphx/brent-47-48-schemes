import Brent.Paper2.RestrictedTangents.External.StationaryTransfer

/-! The finite-dimensional composition of the stationary-quartet proof.
Once the actual scalar directions and four core chart velocities are
bound, the same proof works over any field. The only new linear algebra
is the solution of a 4 by 4 pivot system. -/
namespace Brent.Paper2.RestrictedTangents.External
open Brent
open scoped BigOperators
noncomputable section

variable {K : Type*} [Field K]

abbrev Numbered (K : Type*) := Fin 2304 → K

def stationaryK (F : Finset (Fin 48)) (v : Numbered K) : Prop :=
  ∀ x, coordinateTerm x ∈ F → v x = 0

def scaleSpan (s : ScalingIndex → Numbered K) : Submodule K (Numbered K) :=
  Submodule.span K (Set.range s)

def chartSpan (d : Fin 4 → Numbered K) : Submodule K (Numbered K) :=
  Submodule.span K (Set.range d)

def removeScalePart (g : Gauge) (s : ScalingIndex → Numbered K)
    (v : Numbered K) : Numbered K :=
  ∑ z : ScalingIndex, v (gaugeCoord g z) • s z

def removeScale (g : Gauge) (s : ScalingIndex → Numbered K)
    (v : Numbered K) : Numbered K :=
  v - removeScalePart g s v

theorem scalePart_mem_span (g : Gauge) (s : ScalingIndex → Numbered K)
    (v : Numbered K) : removeScalePart g s v ∈ scaleSpan s := by
  apply Submodule.sum_mem
  intro z _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩)

theorem scalePart_mem (J : Submodule K (Numbered K)) (g : Gauge)
    (s : ScalingIndex → Numbered K) (hs : ∀ z, s z ∈ J)
    (v : Numbered K) : removeScalePart g s v ∈ J := by
  apply Submodule.sum_mem
  intro z _
  exact Submodule.smul_mem _ _ (hs z)

theorem removeScale_mem (J : Submodule K (Numbered K)) (g : Gauge)
    (s : ScalingIndex → Numbered K) (hs : ∀ z, s z ∈ J)
    (v : Numbered K) (hv : v ∈ J) : removeScale g s v ∈ J :=
  Submodule.sub_mem _ hv (scalePart_mem J g s hs v)

theorem removeScale_gauge (g : Gauge) (s : ScalingIndex → Numbered K)
    (hp : ∀ z z', s z (gaugeCoord g z') = if z = z' then 1 else 0)
    (v : Numbered K) (z : ScalingIndex) :
    removeScale g s v (gaugeCoord g z) = 0 := by
  simp [removeScale,removeScalePart,hp,mul_ite,Finset.sum_ite_eq',Finset.sum_ite_eq]

theorem scalePart_stationaryK (g : Gauge) (s : ScalingIndex → Numbered K)
    (hs : ∀ z x, coordinateTerm x ≠ z.1 → s z x = 0)
    (F : Finset (Fin 48)) (v : Numbered K) (hv : stationaryK F v) :
    stationaryK F (removeScalePart g s v) := by
  intro x hx
  simp only [removeScalePart,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z.1 ∈ F
  · rw [hv _ (by simpa [gaugeCoord_term] using hz),zero_mul]
  · have hne : coordinateTerm x ≠ z.1 := by
      intro he
      exact hz (he ▸ hx)
    rw [hs z x hne,mul_zero]

theorem removeScale_stationary (g : Gauge) (s : ScalingIndex → Numbered K)
    (hs : ∀ z x, coordinateTerm x ≠ z.1 → s z x = 0)
    (F : Finset (Fin 48)) (v : Numbered K) (hv : stationaryK F v) :
    stationaryK F (removeScale g s v) := by
  intro x hx
  change v x - removeScalePart g s v x = 0
  rw [hv x hx,scalePart_stationaryK g s hs F v hv x hx,sub_zero]

def chartPivots (g : Gauge) (s : ScalingIndex → Numbered K)
    (d : Fin 4 → Numbered K) : Matrix (Fin 4) (Fin 4) K :=
  fun k j => removeScale g s (d j) (corePivot k)

/-- Any tangent stationary on a certified quartet belongs to the
span of the actual scalings and the four original core chart velocities.
The injectivity premise is supplied by StationaryTransfer, not by an
unverified assertion that modular kernel vectors lift to characteristic zero. -/
theorem stationary_span_of_injectivity
    (J : Submodule K (Numbered K)) (g : Gauge)
    (s : ScalingIndex → Numbered K) (d : Fin 4 → Numbered K)
    (hs : ∀ z, s z ∈ J)
    (hg : ∀ z z', s z (gaugeCoord g z') = if z = z' then 1 else 0)
    (hsupp : ∀ z x, coordinateTerm x ≠ z.1 → s z x = 0)
    (hd : ∀ j, d j ∈ J)
    (hcore : ∀ j, stationaryK externalTerms (d j))
    (hp : (chartPivots g s d).det ≠ 0)
    (F : Finset (Fin 48)) (hF : F ⊆ externalTerms)
    (hinj : ∀ w ∈ J, (∀ x, constrained g F x → w x = 0) → w = 0)
    (v : Numbered K) (hv : v ∈ J) (hstat : stationaryK F v) :
    v ∈ scaleSpan s ⊔ chartSpan d := by
  classical
  let u := removeScale g s v
  have huJ : u ∈ J := removeScale_mem J g s hs v hv
  have huG : ∀ z, u (gaugeCoord g z) = 0 := removeScale_gauge g s hg v
  have huF : stationaryK F u := removeScale_stationary g s hsupp F v hstat
  let M := chartPivots g s d
  have hM : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hp)
  obtain ⟨a,ha⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hM (fun k => u (corePivot k))
  let b : Numbered K := ∑ j : Fin 4, a j • removeScale g s (d j)
  have hbJ : b ∈ J := by
    apply Submodule.sum_mem
    intro j _
    exact Submodule.smul_mem _ _ (removeScale_mem J g s hs _ (hd j))
  have hbG (z : ScalingIndex) : b (gaugeCoord g z) = 0 := by
    simp [b,removeScale_gauge g s hg]
  have hbF : stationaryK F b := by
    intro x hx
    simp only [b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    rw [removeScale_stationary g s hsupp externalTerms (d j) (hcore j) x (hF hx),mul_zero]
  have hbP (k : Fin 4) : b (corePivot k) = u (corePivot k) := by
    have h := congrFun ha k
    simpa [M,chartPivots,Matrix.mulVec,dotProduct,b,mul_comm] using h
  have hw : u - b = 0 := by
    apply hinj (u-b) (Submodule.sub_mem _ huJ hbJ)
    intro x hx
    change u x - b x = 0
    rcases hx with hx | ⟨z,rfl⟩ | ⟨j,rfl⟩
    · rw [huF x hx,hbF x hx,sub_zero]
    · rw [huG z,hbG z,sub_zero]
    · rw [hbP j,sub_self]
  have hbspan : b ∈ scaleSpan s ⊔ chartSpan d := by
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact le_sup_right (Submodule.subset_span ⟨j,rfl⟩)
    · exact le_sup_left (scalePart_mem_span g s (d j))
  have huspan : u ∈ scaleSpan s ⊔ chartSpan d := by
    rw [sub_eq_zero.mp hw]
    exact hbspan
  have hpart : removeScalePart g s v ∈ scaleSpan s ⊔ chartSpan d :=
    le_sup_left (scalePart_mem_span g s v)
  have hsum := Submodule.add_mem _ huspan hpart
  have he : u + removeScalePart g s v = v := by
    dsimp [u,removeScale]
    abel
  rwa [he] at hsum

def numberedSupportK (v : Numbered K) : Finset (Fin 48) := by
  classical
  exact externalTerms.filter fun s => ∃ x : Fin 2304, coordinateTerm x = s ∧ v x ≠ 0

theorem numberedSupportK_subset (v : Numbered K) :
    numberedSupportK v ⊆ externalTerms := Finset.filter_subset _ _

theorem support_stationaryK (v : Numbered K) (F : Finset (Fin 48))
    (hF : F ⊆ externalTerms \ numberedSupportK v) : stationaryK F v := by
  classical
  intro x hx
  have h := Finset.mem_sdiff.mp (hF hx)
  by_contra hn
  exact h.2 (Finset.mem_filter.mpr ⟨h.1,⟨x,rfl,hn⟩⟩)

theorem support_lower_of_stationary_span
    (J W : Submodule K (Numbered K))
    (h : ∀ v ∈ J, ∀ i : Fin 4, ∀ F : Finset (Fin 48),
      F ∈ quartets i → stationaryK F v → v ∈ W)
    (v : Numbered K) (hv : v ∈ J) (hn : v ∉ W) :
    16 ≤ (numberedSupportK v).card := by
  refine support_lower_bound numberedSupportK (fun v => v ∈ W) (fun v => v ∈ J)
    numberedSupportK_subset ?_ v hv hn
  intro w hw i F hF hstat
  exact h w hw i F hF (support_stationaryK w F hstat)

end
end Brent.Paper2.RestrictedTangents.External

#print axioms Brent.Paper2.RestrictedTangents.External.stationary_span_of_injectivity
#print axioms Brent.Paper2.RestrictedTangents.External.support_lower_of_stationary_span
