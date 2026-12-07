import Brent.Paper2.RestrictedDimensions.Saturation.ActionFirstOrder

/-! Restrict the previously certified 147 rows to the actual 143 axes
of one surface and the normalized symmetry group. The rational minor
is transferred to characteristic zero by an injective field map. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily
open Brent.Paper2.RestrictedTangents.Transverse
open scoped BigOperators
noncomputable section

section Map
variable {K L : Type*} [Field K] [Field L]

theorem derivativeEval_map (f : K →+* L) (t : K) (q : Coeffs) :
    f (derivativeEval t q) = derivativeEval (f t) q := by
  induction q with
  | nil => simp [derivativeEval]
  | cons a q ih => simp [derivativeEval,eval_hom,ih]

theorem quotientVelocity_map (f : K →+* L) (t : K) (N D : Coeffs) :
    f (quotientVelocity t N D) = quotientVelocity (f t) N D := by
  simp [quotientVelocity,eval_hom,derivativeEval_map]

theorem familyVelocity_map (f : K →+* L) (D : Family) (t : K) :
    (familyVelocity D t).map f = familyVelocity D (f t) := by
  apply point_eq <;> intro s a <;>
    exact quotientVelocity_map f t _ _

theorem point_map (f : K →+* L) (D : Family) (t : K) :
    (point D t).map f = point D (f t) := by
  apply point_eq <;> intro s a <;> simp [Decomposition.map,point,eval_hom]

theorem coordinate_map (f : K →+* L) (p : Dec K) (x : V) :
    (p.map f).coordinates x = f (p.coordinates x) := by
  rcases x with ⟨s,m,a⟩
  cases m <;> rfl

theorem zeroPoint_map (f : K →+* L) :
    (zeroPoint : Dec K).map f = zeroPoint := by
  apply point_eq <;> intro s a <;> simp [zeroPoint,Decomposition.map]

theorem chartVelocity_map (f : K →+* L) (c : Fin 4) (t : K) :
    (chartVelocity c t).map f = chartVelocity c (f t) := by
  rw [chartVelocity_binding,chartVelocity_binding]
  unfold transportVelocity
  rw [map_patch,zeroPoint_map,map_scalePair,map_applyMaps,
    map_transportAt,familyVelocity_map,map_zero]
  congr 2 <;> funext s <;> exact map_weightAt f _ t

theorem externalVariation_map (f : K →+* L) (t : K) :
    (RestrictedTangents.External.variation t).map f = RestrictedTangents.External.variation (f t) := by
  apply point_eq <;> intro s a <;>
    simp [RestrictedTangents.External.variation,Decomposition.map,eval_hom]

theorem combinedRows_map (f : K →+* L) (t : K)
    (dir : Fin 141 → Gen) (i : Fin 147) (x : V) :
    rows (f t) dir i x = f (rows t dir i x) := by
  unfold rows
  split_ifs with h₁ h₂ h₃
  · rw [← point_map f Lwh.family t,Orbit.coefficient_map]
  · rw [← show (curveVelocity t).map f = curveVelocity (f t) from
        familyVelocity_map f Lwh.family t,coordinate_map]
  · rw [← chartVelocity_map f _ t,coordinate_map]
  · rw [← externalVariation_map f t,coordinate_map]

theorem projected_map (f : K →+* L) (t : K)
    (dir : Fin 141 → Gen) (cols : Fin 147 → Fin 2304) :
    (projected t dir cols).map f = projected (f t) dir cols := by
  ext i j
  exact (combinedRows_map f t dir i ((variableNumber 48).symm (cols j))).symm

theorem combined_independent_of_det (t : K) (dir : Fin 141 → Gen)
    (cols : Fin 147 → Fin 2304) (h : (projected t dir cols).det ≠ 0) :
    LinearIndependent K (rows t dir) := by
  let restrict : (V → K) →ₗ[K] (Fin 147 → K) :=
    { toFun := fun f j => f ((variableNumber 48).symm (cols j))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact LinearIndependent.of_comp restrict
    (Matrix.linearIndependent_rows_of_det_ne_zero h)

end Map

def combinedIndex (c : Fin 4) (j : Fin 143) : Fin 147 :=
  if h : j.val < 142 then ⟨j.val,by omega⟩ else ⟨142+c.val,by omega⟩

theorem combinedIndex_injective (c : Fin 4) : Function.Injective (combinedIndex c) := by
  intro i j hij
  have he := congrArg Fin.val hij
  unfold combinedIndex at he
  split_ifs at he <;> dsimp only at he <;> apply Fin.ext <;> omega

section Derivative
variable (K : Type) [Field K] [CharZero K]

theorem actual_derivative_rows (c : Fin 4) (t : K) (ht : t ≠ 0)
    (j : Fin 143) (x : V) :
    derivative (normalizedFamily K c t ht) j x = rows t chosen (combinedIndex c j) x := by
  by_cases h : j.val < 141
  · let k : Fin 141 := ⟨j.val,h⟩
    have hj : j = orbitIndex k := Fin.ext rfl
    rw [hj,normalized_sym_derivative]
    simp [combinedIndex,orbitIndex,rows,k,h,show j.val < 142 by omega]
  · by_cases htj : j.val = 141
    · have hj : j = tIndex := Fin.ext htj
      subst j
      rw [normalized_t_derivative]
      simp [combinedIndex,tIndex,rows]
    · have hj : j = hIndex := Fin.ext (by simp [hIndex]; omega)
      subst j
      rw [normalized_h_derivative]
      have hc : 142+c.val < 146 := by omega
      simp [combinedIndex,hIndex,rows,hc,show ¬ 142+c.val < 141 by omega,
        show 142+c.val ≠ 141 by omega]

theorem quarter_combined_independent :
    LinearIndependent K (rows (1/4 : K) chosen) := by
  let f : Rat →+* K := Rat.castHom K
  have h : (projected (1/4 : Rat) chosen Quarter.columns).det ≠ 0 := by
    rw [chosen_quarter]
    exact Quarter.minor_nonzero
  have hm : (projected (1/4 : K) chosen Quarter.columns).det ≠ 0 := by
    have he := projected_map f (1/4 : Rat) chosen Quarter.columns
    have hf : f (1/4 : Rat) = (1/4 : K) := by norm_num [f]
    rw [hf] at he
    rw [← he,← f.map_det]
    exact fun hz => h (f.injective (by simpa only [map_zero] using hz))
  exact combined_independent_of_det _ _ _ hm

theorem two_combined_independent :
    LinearIndependent K (rows (2 : K) chosen) := by
  let f : Rat →+* K := Rat.castHom K
  have h : (projected (2 : Rat) chosen Two.columns).det ≠ 0 := by
    rw [chosen_two]
    exact Two.minor_nonzero
  have hm : (projected (2 : K) chosen Two.columns).det ≠ 0 := by
    have he := projected_map f (2 : Rat) chosen Two.columns
    have hf : f (2 : Rat) = (2 : K) := by norm_num [f]
    rw [hf] at he
    rw [← he,← f.map_det]
    exact fun hz => h (f.injective (by simpa only [map_zero] using hz))
  exact combined_independent_of_det _ _ _ hm

theorem marked_combined_independent (i : Fin 2) :
    LinearIndependent K (rows (specialParameter (K:=K) i) chosen) := by
  fin_cases i
  · exact quarter_combined_independent K
  · exact two_combined_independent K

theorem marked_derivative_independent (i : Fin 2) (c : Fin 4) :
    LinearIndependent K
      (derivative (normalizedFamily K c (specialParameter (K:=K) i)
        (specialParameter_ne i))).row := by
  have h := (marked_combined_independent K i).comp
    (combinedIndex c) (combinedIndex_injective c)
  have he : (derivative (normalizedFamily K c (specialParameter (K:=K) i)
      (specialParameter_ne i))).row =
      rows (specialParameter (K:=K) i) chosen ∘ combinedIndex c := by
    funext j x
    exact actual_derivative_rows K c _ _ j x
  rw [he]
  exact h

end Derivative
end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.actual_derivative_rows
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.marked_derivative_independent
