import Brent.Paper2.Archive.Ambient.CatalogueGauge
import Brent.Paper2.Archive.SixthLine.ResidualBinding
import Brent.Paper2.Geometry.CatalogueFormalComparison

/-! The actual centered catalogue quotient and the archived sparse
quotient are isomorphic, not merely tangent-equivalent. Both
substitutions are defined on every ambient coordinate, and equality
of ideals is checked after quotienting (including nilpotents). -/
namespace Brent.Paper2.Geometry.CatalogueSparseEquiv
open MvPowerSeries Brent.Paper2.Formal
open Archive.AmbientChart
open Archive.AmbientChart.FormalSource hiding S
open Archive.AmbientChart.CatalogueGauge
open Archive.AmbientChart.ScaledSymmetry
open Archive.AmbientChart.Differential
open scoped BigOperators

abbrev A := MvPowerSeries V48 Rat
abbrev U := AmbientSeries
noncomputable abbrev J : Ideal A := idealAt (dps48 Rat)
noncomputable abbrev I : Ideal U := Closure.equationsIdeal rawError

noncomputable def cat : Dec A :=
  ofCoords (fun x => C ((dps48 Rat).coordinates x)+X x)
noncomputable def sp : Dec U :=
  ⟨fun s a => rawFactor s 0 (flatIndex a),
   fun s a => rawFactor s 1 (flatIndex a),
   fun s a => rawFactor s 2 (flatIndex a)⟩

theorem cat_coord (x : V48) :
    cat.coordinates x=C ((dps48 Rat).coordinates x)+X x := by
  obtain ⟨s,m,a⟩ := x
  cases m <;> rfl

theorem sp_factor (s : Fin 48) (m : Fin 3) (i : Fin 16) :
    factor sp s m i=rawFactor s m i := by
  fin_cases m <;> simp [sp,factor,flat_unflat]

theorem cat_mark : cat.map constantCoeff=dps48 Rat := by
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    simp [cat,ofCoords,Brent.Decomposition.map,Brent.Decomposition.coordinates]

theorem sp_mark : sp.map constantCoeff=sparsePoint := by
  apply Brent.Decomposition.eq_of_components <;> funext s a <;>
    simp [sp,sparsePoint,Brent.Decomposition.map,rawFactor]

theorem sparse_mark : toSparse (RingHom.id Rat) (dps48 Rat)=sparsePoint := by
  apply Brent.Decomposition.eq_of_components
  · funext s a
    simpa [factor,sparsePoint,unflat_flat] using sparse_mark_entries s 0 (flatIndex a)
  · funext s a
    simpa [factor,sparsePoint,unflat_flat] using sparse_mark_entries s 1 (flatIndex a)
  · funext s a
    simpa [factor,sparsePoint,unflat_flat] using sparse_mark_entries s 2 (flatIndex a)

theorem catalogue_mark : toCatalogue (RingHom.id Rat) sparsePoint=dps48 Rat := by
  rw [← sparse_mark,catalogue_sparse]

noncomputable def forwardVars (k : Fin 2304) : A :=
  factor (toSparse C cat) (slotTerm k) (slotMode k) (slotEntry k)-
    C (sparseMark (slotTerm k) (slotMode k) (slotEntry k))

noncomputable def reverseVars (x : V48) : U :=
  (toCatalogue C sp).coordinates x-C ((dps48 Rat).coordinates x)

theorem forward_centered (k : Fin 2304) : constantCoeff (forwardVars k)=0 := by
  unfold forwardVars
  rw [map_sub,← map_factor,map_toSparse,cat_mark]
  have h : (constantCoeff : A →+* Rat).comp C=RingHom.id Rat := by ext r; simp
  rw [h,sparse_mark_entries,constantCoeff_C,sub_self]

theorem reverse_centered (x : V48) : constantCoeff (reverseVars x)=0 := by
  have h : (constantCoeff : U →+* Rat).comp C=RingHom.id Rat := by ext r; simp
  have he := congrArg (fun d : Dec Rat => d.coordinates x)
    (map_toCatalogue (constantCoeff : U →+* Rat) C sp)
  rw [h,sp_mark,catalogue_mark] at he
  obtain ⟨s,m,a⟩ := x
  cases m <;> simpa [reverseVars,Brent.Decomposition.map,
    Brent.Decomposition.coordinates,map_sub,constantCoeff_C] using sub_eq_zero.mpr he

noncomputable def forward : U →+* A :=
  (substAlgHom (hasSubst_of_constantCoeff_zero forward_centered)).toRingHom
noncomputable def reverse : A →+* U :=
  (substAlgHom (hasSubst_of_constantCoeff_zero reverse_centered)).toRingHom

theorem forward_C (c : Rat) : forward (C c)=C c := by simp [forward]
theorem reverse_C (c : Rat) : reverse (C c)=C c := by simp [reverse]
theorem forward_X (k : Fin 2304) : forward (X k)=forwardVars k :=
  substAlgHom_X _ _
theorem reverse_X (x : V48) : reverse (X x)=reverseVars x :=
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

theorem reverse_coord (x : V48) :
    reverse (cat.coordinates x)=(toCatalogue C sp).coordinates x := by
  rw [cat_coord,map_add,reverse_C,reverse_X,reverseVars]
  ring

theorem reverse_cat : cat.map reverse=toCatalogue C sp := by
  apply Brent.Decomposition.eq_of_components
  · funext s a
    exact reverse_coord (s,Brent.Mode.u,a)
  · funext s a
    exact reverse_coord (s,Brent.Mode.v,a)
  · funext s a
    exact reverse_coord (s,Brent.Mode.w,a)

theorem forward_C_comp : forward.comp C=C := by ext c; exact forward_C c
theorem reverse_C_comp : reverse.comp C=C := by ext c; exact reverse_C c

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

theorem reverse_forwardVars (k : Fin 2304) : reverse (forwardVars k)=X k := by
  rw [forwardVars,map_sub,← map_factor,map_toSparse,reverse_C_comp,
    reverse_cat,sparse_catalogue,sp_factor,rawFactor,reverse_C,slot_roundtrip]
  ring

theorem forward_reverse (p : A) : forward (reverse p)=p := by
  change subst forwardVars (subst reverseVars p)=p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero reverse_centered)
    (hasSubst_of_constantCoeff_zero forward_centered)]
  have h : (fun x => subst forwardVars (reverseVars x))=(X : V48 → A) :=
    funext forward_reverseVars
  rw [h,subst_self,id_eq]

theorem reverse_forward (p : U) : reverse (forward p)=p := by
  change subst reverseVars (subst forwardVars p)=p
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero forward_centered)
    (hasSubst_of_constantCoeff_zero reverse_centered)]
  have h : (fun x => subst reverseVars (forwardVars x))=(X : Fin 2304 → U) :=
    funext reverse_forwardVars
  rw [h,subst_self,id_eq]

noncomputable def coordinateEquiv : U ≃+* A :=
  { forward with invFun := reverse, left_inv := reverse_forward,
    right_inv := forward_reverse }

theorem cat_residual (e : E48) :
    eqAt (dps48 Rat) e=cat.entry e.1 e.2.1 e.2.2-
      C (matrixMultiplicationEntry Rat e.1 e.2.1 e.2.2) := by
  exact eval₂_equation_gen _ _ _

theorem sparse_residual (e : TransportCheck.Large) :
    rawError e=error (C 4) sp (unflat e.1,unflat e.2.1,unflat e.2.2) := by
  unfold rawError error Brent.Decomposition.entry
  rw [map_mul]
  have h : C (matrixMultiplicationEntry Rat (unflat e.1) (unflat e.2.1) (unflat e.2.2)) =
      (matrixMultiplicationEntry U (unflat e.1) (unflat e.2.1) (unflat e.2.2)) := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  rw [h]
  simp [sp,flat_unflat]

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

theorem reverse_ideal_le : J.map reverse≤I := by
  rw [Ideal.map_le_iff_le_comap]
  apply Ideal.span_le.mpr
  rintro _ ⟨e,rfl⟩
  change reverse (eqAt (dps48 Rat) e)∈I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  let f := Ideal.Quotient.mk I
  have hz (i : EqIdx) : error ((f.comp C) 4) (sp.map f) i=0 := by
    obtain ⟨a,b,c⟩ := i
    have hh := Closure.mem_equationsIdeal rawError (flatIndex a,flatIndex b,flatIndex c)
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hh
    rw [sparse_residual,error_map] at h
    simpa only [unflat_flat,RingHom.comp_apply] using h
  have hs := (toCatalogue_solves_iff (f.comp C) (sp.map f)).mpr hz
  have hd : cat.map (f.comp reverse)=toCatalogue (f.comp C) (sp.map f) := by
    rw [← Brent.Decomposition.map_map,reverse_cat,map_toCatalogue]
  have hsol : (cat.map (f.comp reverse)).Solves := hd ▸ hs
  have he := hsol e.1 e.2.1 e.2.2
  change (f.comp reverse) (eqAt (dps48 Rat) e)=0
  rw [cat_residual,map_sub]
  apply sub_eq_zero.mpr
  have ht : (f.comp reverse) (C (matrixMultiplicationEntry Rat e.1 e.2.1 e.2.2))=
      matrixMultiplicationEntry (U ⧸ I) e.1 e.2.1 e.2.2 := by
    unfold matrixMultiplicationEntry
    split_ifs <;> simp
  rw [ht]
  simpa [Brent.Decomposition.entry,Brent.Decomposition.map,map_sum,map_mul] using he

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
