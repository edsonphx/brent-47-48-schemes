import Brent.Paper2.RestrictedDimensions.Saturation.ActionGerm

/-! Exact first-order specialization of the original surface. The
t-axis identity follows by specialization of the exact zero section,
not by assuming that matching tangent vectors integrate. -/
namespace Brent.Paper2.RestrictedDimensions.Saturation
open Brent Brent.Paper2.Early.RationalFamilies Brent.Paper2.GermFamily TrivSqZeroExt
open scoped BigOperators
noncomputable section

variable {K : Type} [Field K] [CharZero K]
open Brent.Paper2.RestrictedTangents.Transverse in
theorem fraction_first (t : K) (N D : Coeffs)
    (hd : IsUnit (eval (⟨t,1⟩ : DualNumber K) D)) :
    fraction (⟨t,1⟩ : DualNumber K) N D hd =
      ⟨eval t N / eval t D, quotientVelocity t N D⟩ := by
  have hn : eval t D ≠ 0 := by
    have h := (hd.map (Jets.forget K)).ne_zero
    rw [eval_hom] at h
    exact h
  symm
  exact divideUnit_unique _ _ _ hd (quotient_dual t N D hn)

theorem familyPoint_first (D : Family) (t : K)
    (hd : IsUnit (eval (⟨t,1⟩ : DualNumber K) D)) :
    (familyPoint D (⟨t,1⟩ : DualNumber K) hd).tangentPart =
      RestrictedTangents.Transverse.familyVelocity D t := by
  apply point_eq <;> intro s a <;>
    simp [Decomposition.tangentPart,familyPoint,fraction_first,
      RestrictedTangents.Transverse.familyVelocity]

theorem tParam_jet {n : Nat} (t : K) (i j : Fin n) :
    germJet K n j (tParam K t i) =
      (⟨t,if i=j then 1 else 0⟩ : DualNumber K) := by
  rw [tParam,map_add,germJet_algebraMap_k,germJet_param]
  by_cases he : i=j <;> simp [he,TrivSqZeroExt.algebraMap_eq_inl] <;> rfl

theorem zero_section_first (c : Fin 4) (t : K) (ht : t ≠ 0)
    (hd : Denominators c (⟨t,1⟩ : DualNumber K) 0) :
    actualSurface c (⟨t,1⟩ : DualNumber K) 0 hd =
      familyPoint Lwh.family (⟨t,1⟩ : DualNumber K) hd.base := by
  let q : Germ K 1 := tParam K t 0
  let e : Denominators c q (0 : Germ K 1) :=
    germDenominators_marked K c _ _ t ht (by simp [q]) (by simp)
  let f := germJet K 1 0
  have h := congrArg (fun p : Dec (Germ K 1) => p.map f)
    (surface_zero_germ K c q e)
  rw [actualSurface_map f c _ _ e (e.map f),
    familyPoint_map f _ _ _ (e.map f).base] at h
  have hq : f q = (⟨t,1⟩ : DualNumber K) := by
    simp [f,q,tParam_jet]
  simpa only [hq,map_zero] using h

theorem surface_t_first (c : Fin 4) (t : K) (ht : t ≠ 0)
    (hd : Denominators c (⟨t,1⟩ : DualNumber K) 0) :
    (actualSurface c (⟨t,1⟩ : DualNumber K) 0 hd).tangentPart =
      RestrictedTangents.Transverse.curveVelocity t := by
  rw [zero_section_first c t ht hd,familyPoint_first]
  rfl

theorem familyPoint_const (D : Family) (t : K)
    (hd : IsUnit (eval t D.den))
    (he : IsUnit (eval (Jets.constant K t) D.den)) :
    familyPoint D (Jets.constant K t) he = (point D t).map (Jets.constant K) := by
  rw [← familyPoint_map (Jets.constant K) D t hd he,familyPoint_field]

theorem unitMaps_const (c : Fin 4) (t : K)
    (hd : ∀ m, IsUnit (eval t (polyMap c m).den))
    (he : ∀ m, IsUnit (eval (Jets.constant K t) (polyMap c m).den)) :
    unitMaps c (Jets.constant K t) he = mapLinear (Jets.constant K) (transportAt c t) := by
  rw [← unitMaps_map (Jets.constant K) c t hd he,unitMaps_field]

theorem weightValue_const (w : Weight) (t : K)
    (hd : IsUnit (eval t w.den))
    (he : IsUnit (eval (Jets.constant K t) w.den)) :
    weightValue w (Jets.constant K t) he = Jets.constant K (w.at t) := by
  rw [weightValue,← fraction_map (Jets.constant K) t w.num w.den hd he,
    fraction_field,Weight.at]

theorem surface_constant (c : Fin 4) (t : K) (ht : t ≠ 0)
    (hd : Denominators c (Jets.constant K t) 0) :
    actualSurface c (Jets.constant K t) 0 hd =
      (point Lwh.family t).map (Jets.constant K) := by
  let e := fieldDenominators c t (0 : K) ht (chartDen_zero K c)
  have h := actualSurface_map (Jets.constant K) c t 0 e (e.map (Jets.constant K))
  rw [actualSurface_field,surface_zero c t ht] at h
  simpa only [map_zero] using h.symm

theorem tangent_patch (S : Finset Terms) (P Q : Dec (DualNumber K)) :
    (patch S P Q).tangentPart = patch S P.tangentPart Q.tangentPart := by
  apply point_eq <;> intro s a <;> by_cases hs : s ∈ S <;>
    simp [patch,Decomposition.tangentPart,hs]

theorem tangent_applyMaps (M : LinearMaps K) (P : Dec (DualNumber K)) :
    (applyMaps (mapLinear (Jets.constant K) M) P).tangentPart =
      applyMaps M P.tangentPart := by
  apply point_eq <;> intro s a <;>
    simp [applyMaps,mapLinear,Decomposition.tangentPart,TrivSqZeroExt.snd_sum,
      DualNumber.snd_mul,Jets.constant]

theorem tangent_scalePair (l m : Terms → K) (P : Dec (DualNumber K)) :
    (scalePair (Jets.constant K ∘ l) (Jets.constant K ∘ m) P).tangentPart =
      scalePair l m P.tangentPart := by
  apply point_eq <;> intro s a <;>
    simp [scalePair,Decomposition.tangentPart,DualNumber.snd_mul,Jets.constant]

theorem tangent_constant (P : Dec K) :
    (P.map (Jets.constant K)).tangentPart = RestrictedTangents.Transverse.zeroPoint := by
  apply point_eq <;> intro s a <;> rfl

theorem chartVelocity_binding (c : Fin 4) (t : K) :
    RestrictedTangents.Transverse.chartVelocity c t =
      RestrictedTangents.Transverse.transportVelocity (support c) (transportAt c t)
        (RestrictedDimensions.weight c) (chartData c) t := by
  fin_cases c <;> rfl

theorem surface_h_first (c : Fin 4) (t : K) (ht : t ≠ 0)
    (hd : Denominators c (Jets.constant K t) (⟨0,1⟩ : DualNumber K)) :
    (actualSurface c (Jets.constant K t) (⟨0,1⟩ : DualNumber K) hd).tangentPart =
      RestrictedTangents.Transverse.chartVelocity c t := by
  let d := fieldDenominators c t (0 : K) ht (chartDen_zero K c)
  have hl : (fun s => weightValue (RestrictedDimensions.weight c s) (Jets.constant K t)
      (hd.weight s)) = Jets.constant K ∘ (fun s => (RestrictedDimensions.weight c s).at t) := by
    funext s
    exact weightValue_const _ _ (d.weight s) (hd.weight s)
  have hr : (fun s => weightValue (RestrictedDimensions.weight c s).inv (Jets.constant K t)
      (hd.invWeight s)) = Jets.constant K ∘ (fun s => (RestrictedDimensions.weight c s).inv.at t) := by
    funext s
    exact weightValue_const _ _ (d.invWeight s) (hd.invWeight s)
  rw [actualSurface,tangent_patch,familyPoint_const _ _ d.base hd.base,tangent_constant,
    hl,hr,unitMaps_const c t d.transport hd.transport,tangent_scalePair,
    tangent_applyMaps,familyPoint_first,chartVelocity_binding]
  rfl

end
end Brent.Paper2.RestrictedDimensions.Saturation

#print axioms Brent.Paper2.RestrictedDimensions.Saturation.surface_t_first
#print axioms Brent.Paper2.RestrictedDimensions.Saturation.surface_h_first
