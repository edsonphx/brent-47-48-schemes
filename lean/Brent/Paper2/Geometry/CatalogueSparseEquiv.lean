import Brent.Paper2.Geometry.CatalogueSparseTransfer

/-! The complementary direction gives the full equivalence between
the centered catalogue and the sparse formal presentation. -/
namespace Brent.Paper2.Geometry.CatalogueSparseEquiv
open MvPowerSeries Brent.Paper2.Formal
open Archive.AmbientChart
open Archive.AmbientChart.FormalSource hiding S
open Archive.AmbientChart.CatalogueGauge
open Archive.AmbientChart.ScaledSymmetry
open Archive.AmbientChart.Differential
open scoped BigOperators

theorem forward_C (c : Rat) : forward (C c)=C c := by simp [forward]
theorem forward_X (k : Fin 2304) : forward (X k)=forwardVars k :=
  substAlgHom_X _ _

theorem forward_raw (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    forward (rawFactor s m i)=factor (toSparse C cat) s m i := by
  rw [rawFactor,map_add,forward_C,forward_X,forwardVars,
    slot_term,slot_mode,slot_entry]
  ring

theorem forward_sp : sp.map forward=toSparse C cat := by
  apply Brent.Decomposition.eq_of_components
  · funext s a
    simpa [sp,factor,Brent.Decomposition.map,unflat_flat] using forward_raw s 0 (flatIndex a)
  · funext s a
    simpa [sp,factor,Brent.Decomposition.map,unflat_flat] using forward_raw s 1 (flatIndex a)
  · funext s a
    simpa [sp,factor,Brent.Decomposition.map,unflat_flat] using forward_raw s 2 (flatIndex a)

theorem forward_C_comp : forward.comp C=C := by ext c; exact forward_C c

theorem forward_reverseVars (x : V48) : forward (reverseVars x)=X x := by
  have h := congrArg (fun d : Dec A => d.coordinates x)
    (map_toCatalogue forward C sp)
  rw [forward_C_comp,forward_sp,catalogue_sparse,cat_coord] at h
  have hm : forward ((toCatalogue C sp).coordinates x) =
      C ((dps48 Rat).coordinates x)+X x := by
    obtain ⟨s,m,a⟩ := x
    cases m <;> exact h
  rw [reverseVars,map_sub,forward_C,hm]
  ring

theorem forward_reverse (p : A) : forward (reverse p)=p := by
  change subst forwardVars (subst reverseVars p)=p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero reverse_centered)
    (hasSubst_of_constantCoeff_zero forward_centered)]
  have h : (fun x => subst forwardVars (reverseVars x))=(X : V48 → A) :=
    funext forward_reverseVars
  rw [h,subst_self,id_eq]

noncomputable def coordinateEquiv : U ≃+* A :=
  { forward with invFun := reverse, left_inv := reverse_forward,
    right_inv := forward_reverse }

theorem forward_ideal_le : I.map forward≤J := by
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  change forward (rawError e)∈J
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let f := Ideal.Quotient.mk J
  have hc : cat.map f=CatalogueFormalComparison.universal := by
    apply Brent.Decomposition.eq_of_components <;> funext s a <;> rfl
  have hs : (cat.map f).Solves := hc ▸ CatalogueFormalComparison.universal_solves
  have hd : (sp.map (f.comp forward))=toSparse (f.comp C) (cat.map f) := by
    rw [← Brent.Decomposition.map_map,forward_sp,map_toSparse]
  have hz := (toSparse_solves_iff (f.comp C) (cat.map f)).mpr hs
  have he := hz (unflat e.1,unflat e.2.1,unflat e.2.2)
  change (f.comp forward) (rawError e)=0
  rw [sparse_residual,error_map,hd,forward_C_comp]
  exact he

theorem forward_ideal : I.map forward=J := by
  apply le_antisymm forward_ideal_le
  have h := Ideal.map_mono (f:=forward) reverse_ideal_le
  rw [Ideal.map_map] at h
  have hc : forward.comp reverse=RingHom.id A := by ext p; exact forward_reverse p
  simpa [hc] using h

/-- The centered quotient of the actual catalogue maps to the exact
five-base slice with the 141 symmetry coordinates and one formal
transport coordinate retained. -/
noncomputable def catalogueToSparse :
    CatalogueFormalComparison.Q ≃+* (U ⧸ I) :=
  (Ideal.quotientEquiv I J coordinateEquiv forward_ideal.symm).symm

noncomputable def catalogueToSlice :
    CatalogueFormalComparison.Q ≃+*
      (Archive.SixthLine.Iterated ⧸ Closure.equationsIdeal
        (fun e => PowerSeries.C (Archive.SixthLine.initialResidual
          Archive.SixthLine.flow.x e))) :=
  catalogueToSparse.trans Archive.SixthLine.ambientToSlice

end Brent.Paper2.Geometry.CatalogueSparseEquiv
