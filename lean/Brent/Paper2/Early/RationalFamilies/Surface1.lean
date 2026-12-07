import Brent.Paper2.Early.RationalFamilies.Surface1Data
import Brent.Paper2.Early.RationalFamilies.Chart1

namespace Brent.Paper2.Early.RationalFamilies.Surface1
open scoped BigOperators
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem anchor_u (a : Entry) (s : Terms) (hs : s ∈ support) :
    anchorCheck Lwh.family uMap Lwh.family.u [1] [1] s a = true := by
  have hh : ∀ s : Terms, if s ∈ support then
      anchorCheck Lwh.family uMap Lwh.family.u [1] [1] s a = true else True := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [hs, if_true] using hh s

theorem fixed_u (a : Entry) (s : Terms) (hs : s ∉ support) :
    fixedCheck Lwh.family Chart1.family Lwh.family.u Chart1.family.u s a = true := by
  have hh : ∀ s : Terms, if s ∈ support then True else
      fixedCheck Lwh.family Chart1.family Lwh.family.u Chart1.family.u s a = true := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [hs, if_false] using hh s

theorem anchor_v (a : Entry) (s : Terms) (hs : s ∈ support) :
    anchorCheck Lwh.family vMap Lwh.family.v (correction s).num (correction s).den s a = true := by
  have hh : ∀ s : Terms, if s ∈ support then
      anchorCheck Lwh.family vMap Lwh.family.v (correction s).num (correction s).den s a = true else True := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [hs, if_true] using hh s

theorem fixed_v (a : Entry) (s : Terms) (hs : s ∉ support) :
    fixedCheck Lwh.family Chart1.family Lwh.family.v Chart1.family.v s a = true := by
  have hh : ∀ s : Terms, if s ∈ support then True else
      fixedCheck Lwh.family Chart1.family Lwh.family.v Chart1.family.v s a = true := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [hs, if_false] using hh s

theorem anchor_w (a : Entry) (s : Terms) (hs : s ∈ support) :
    anchorCheck Lwh.family wMap Lwh.family.w (correction s).inv.num (correction s).inv.den s a = true := by
  have hh : ∀ s : Terms, if s ∈ support then
      anchorCheck Lwh.family wMap Lwh.family.w (correction s).inv.num (correction s).inv.den s a = true else True := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [hs, if_true] using hh s

theorem fixed_w (a : Entry) (s : Terms) (hs : s ∉ support) :
    fixedCheck Lwh.family Chart1.family Lwh.family.w Chart1.family.w s a = true := by
  have hh : ∀ s : Terms, if s ∈ support then True else
      fixedCheck Lwh.family Chart1.family Lwh.family.w Chart1.family.w s a = true := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  simpa only [hs, if_false] using hh s

theorem zero_u (a : Entry) (s : Terms) :
    zeroAnchorCheck Lwh.family Chart1.family Lwh.family.u Chart1.family.u s a = true := by
  have hh : ∀ s : Terms,
      zeroAnchorCheck Lwh.family Chart1.family Lwh.family.u Chart1.family.u s a = true := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact hh s

theorem zero_v (a : Entry) (s : Terms) :
    zeroAnchorCheck Lwh.family Chart1.family Lwh.family.v Chart1.family.v s a = true := by
  have hh : ∀ s : Terms,
      zeroAnchorCheck Lwh.family Chart1.family Lwh.family.v Chart1.family.v s a = true := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact hh s

theorem zero_w (a : Entry) (s : Terms) :
    zeroAnchorCheck Lwh.family Chart1.family Lwh.family.w Chart1.family.w s a = true := by
  have hh : ∀ s : Terms,
      zeroAnchorCheck Lwh.family Chart1.family Lwh.family.w Chart1.family.w s a = true := by
    rcases a with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide +kernel
  exact hh s

section
variable {K : Type*} [Field K] [CharZero K]

def surface (t h : K) : Dec K :=
  patch support (point Lwh.family t)
    (scalePair (fun s => (correction s).at t) (fun s => (correction s).inv.at t)
      (applyMaps (maps t) (point Chart1.family h)))

/-- The normalized transported base agrees with D(t) on every selected factor. -/
theorem normalized_base (t : K) (ht : t ≠ 0) :
    patch support (point Lwh.family t)
      (scalePair (fun s => (correction s).at t) (fun s => (correction s).inv.at t)
        (applyMaps (maps t) (point Lwh.family (2 : K)))) =
      point Lwh.family t := by
  have hd : eval t Lwh.family.den ≠ 0 := by simp [Lwh.family, eval, ht]
  have hd2 : eval (2 : K) Lwh.family.den ≠ 0 := by norm_num [Lwh.family, eval]
  have hu : eval t uMap.den ≠ 0 := by simp [uMap, eval]
  have hv : eval t vMap.den ≠ 0 := by simp [vMap, eval, ht]
  have hw : eval t wMap.den ≠ 0 := by simp [wMap, eval, ht]
  apply patch_eq_base
  · intro s a hs
    have eu := anchorFactor t Lwh.family uMap Lwh.family.u [1] [1] s a
      hd hd2 hu (by simp [eval]) (anchor_u a s hs)
    simpa only [eval, Int.cast_one, mul_zero, add_zero, div_one, one_mul,
      scalePair, applyMaps, maps, point] using eu
  · intro s a hs
    exact anchorFactor t Lwh.family vMap Lwh.family.v
      (correction s).num (correction s).den s a hd hd2 hv
      ((correction s).den_ne t ht) (anchor_v a s hs)
  · intro s a hs
    exact anchorFactor t Lwh.family wMap Lwh.family.w
      (correction s).inv.num (correction s).inv.den s a hd hd2 hw
      ((correction s).inv.den_ne t ht) (anchor_w a s hs)

/-- The original stored chart at h=0 is D(2), factor by factor. -/
theorem chart_zero : point Chart1.family (0 : K) = point Lwh.family (2 : K) := by
  have hd2 : eval (2 : K) Lwh.family.den ≠ 0 := by norm_num [Lwh.family, eval]
  have hc : eval (0 : K) Chart1.family.den ≠ 0 := by norm_num [Chart1.family, eval]
  apply point_eq
  · intro s a
    exact zeroAnchorFactor Lwh.family Chart1.family Lwh.family.u Chart1.family.u
      s a hd2 hc (zero_u a s)
  · intro s a
    exact zeroAnchorFactor Lwh.family Chart1.family Lwh.family.v Chart1.family.v
      s a hd2 hc (zero_v a s)
  · intro s a
    exact zeroAnchorFactor Lwh.family Chart1.family Lwh.family.w Chart1.family.w
      s a hd2 hc (zero_w a s)

theorem surface_zero (t : K) (ht : t ≠ 0) :
    surface t 0 = point Lwh.family t := by
  unfold surface
  rw [chart_zero]
  exact normalized_base t ht

/-- The actual two-parameter rational surface, on its denominator open. -/
theorem solves (t h : K) (ht : t ≠ 0) (hh : eval h Chart1.family.den ≠ 0) :
    (surface t h).Solves := by
  have hd : eval t Lwh.family.den ≠ 0 := by
    simp [Lwh.family, eval, ht]
  have hd2 : eval (2 : K) Lwh.family.den ≠ 0 := by norm_num [Lwh.family, eval]
  have hu : eval t uMap.den ≠ 0 := by simp [uMap, eval]
  have hv : eval t vMap.den ≠ 0 := by simp [vMap, eval, ht]
  have hw : eval t wMap.den ≠ 0 := by simp [wMap, eval, ht]
  have hf : patch support (point Lwh.family (2 : K)) (point Chart1.family h) =
      point Chart1.family h :=
    patch_eq support _ _
      (fun s a hs => fixedFactor h Lwh.family Chart1.family Lwh.family.u
        Chart1.family.u s a hd2 hh (fixed_u a s hs))
      (fun s a hs => fixedFactor h Lwh.family Chart1.family Lwh.family.v
        Chart1.family.v s a hd2 hh (fixed_v a s hs))
      (fun s a hs => fixedFactor h Lwh.family Chart1.family Lwh.family.w
        Chart1.family.w s a hd2 hh (fixed_w a s hs))
  have ha : ∀ a b c, partialTensor support
      (scalePair (fun s => (correction s).at t) (fun s => (correction s).inv.at t)
        (applyMaps (maps t) (point Lwh.family (2 : K)))) a b c =
      partialTensor support (point Lwh.family t) a b c := by
    intro a b c
    unfold partialTensor
    apply Finset.sum_congr rfl
    intro s hs
    by_cases hm : s ∈ support
    · have eu := anchorFactor t Lwh.family uMap Lwh.family.u [1] [1] s a
        hd hd2 hu (by simp [eval]) (anchor_u a s hm)
      have ev := anchorFactor t Lwh.family vMap Lwh.family.v
        (correction s).num (correction s).den s b hd hd2 hv
        ((correction s).den_ne t ht) (anchor_v b s hm)
      have ew := anchorFactor t Lwh.family wMap Lwh.family.w
        (correction s).inv.num (correction s).inv.den s c hd hd2 hw
        ((correction s).inv.den_ne t ht) (anchor_w c s hm)
      simp only [eval, Int.cast_one, mul_zero, add_zero, div_one, one_mul] at eu
      simp only [hm, if_true, term, scalePair, applyMaps, maps, point, Weight.at]
      rw [eu, ev, ew]
    · simp [hm]
  exact solves_surface support (maps t) (fun s => (correction s).at t)
    (fun s => (correction s).inv.at t) (point Lwh.family (2 : K))
    (point Chart1.family h) (point Lwh.family t)
    (Lwh.solves 2 hd2) (Chart1.solves h hh) (Lwh.solves t hd) hf
    (fun s _ => (correction s).mul_inv t ht) ha

end
end Brent.Paper2.Early.RationalFamilies.Surface1
