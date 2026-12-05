import Brent.Paper2.Archive.AnchorNormalization

/-! Anchor restoration commutes with specialization when the
initial tuple already satisfies its two anchors. -/
namespace Brent.Paper2.Archive.AnchorNormalization
open PowerSeries
variable {K : Type*} [CommRing K]

theorem multiplier_residue (x y : PowerSeries K)
    (hx : IsUnit x) (hy : IsUnit y)
    (h : constantCoeff x=constantCoeff y) :
    Units.map constantCoeff.toMonoidHom (multiplier x y hx hy)=1 := by
  apply Units.ext
  change constantCoeff (multiplier x y hx hy : PowerSeries K)=1
  have hh := congrArg constantCoeff (multiplier_binding x y hx hy)
  rw [map_mul,← h] at hh
  have hu := hx.map constantCoeff
  apply hu.mul_right_cancel
  simpa using hh

theorem normalize_preserving (z : Tuple (PowerSeries K)) (i j : Fin 16 → Fin 8)
    (v w : Fin 16 → K)
    (hz0 : ∀ s,constantCoeff (z s 0 (i s))=v s)
    (hz1 : ∀ s,constantCoeff (z s 1 (j s))=w s)
    (hv : ∀ s,IsUnit (v s)) (hw : ∀ s,IsUnit (w s)) :
    ∃ z' : Tuple (PowerSeries K),
      (∀ s,z' s 0 (i s)=C (v s)) ∧
      (∀ s,z' s 1 (j s)=C (w s)) ∧
      (∀ s m k,constantCoeff (z' s m k)=constantCoeff (z s m k)) ∧
      (∀ e,aggregate z' e=aggregate z e) := by
  let h0 (s : Fin 16) : IsUnit (z s 0 (i s)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hz0]; exact hv s)
  let h1 (s : Fin 16) : IsUnit (z s 1 (j s)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hz1]; exact hw s)
  let a := fun s => multiplier (z s 0 (i s)) (C (v s)) (h0 s) ((hv s).map C)
  let b := fun s => multiplier (z s 1 (j s)) (C (w s)) (h1 s) ((hw s).map C)
  have ha (s : Fin 16) : Units.map constantCoeff.toMonoidHom (a s)=1 :=
    multiplier_residue _ _ _ _ (by simp [hz0])
  have hb (s : Fin 16) : Units.map constantCoeff.toMonoidHom (b s)=1 :=
    multiplier_residue _ _ _ _ (by simp [hz1])
  refine ⟨rescale z a b,?_,?_,?_,aggregate_rescale z a b⟩
  · intro s
    exact multiplier_binding _ _ _ _
  · intro s
    exact multiplier_binding _ _ _ _
  · intro s m k
    have hA : constantCoeff (a s : PowerSeries K)=1 := congrArg Units.val (ha s)
    have hB : constantCoeff (b s : PowerSeries K)=1 := congrArg Units.val (hb s)
    have hAi : constantCoeff ((↑(a s)⁻¹ : PowerSeries K))=1 := by
      have h := congrArg constantCoeff (Units.inv_mul (a s))
      rw [map_mul,hA,mul_one,map_one] at h
      exact h
    have hBi : constantCoeff ((↑(b s)⁻¹ : PowerSeries K))=1 := by
      have h := congrArg constantCoeff (Units.inv_mul (b s))
      rw [map_mul,hB,mul_one,map_one] at h
      exact h
    fin_cases m <;> simp [rescale,hA,hB,hAi,hBi]

end Brent.Paper2.Archive.AnchorNormalization
