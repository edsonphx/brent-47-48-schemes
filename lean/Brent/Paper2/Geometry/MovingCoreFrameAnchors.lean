import Brent.Paper2.Geometry.MovingCoreFrameAlgebra

/-! Termwise normalization of the actual moving frame, over the
same marked ring as the tensor identities. Neither the section
scalings nor the two restoring anchor multipliers change the
aggregate. All three modes retain their marked coordinates. -/
namespace Brent.Paper2.Geometry.MovingCoreFrame
open Archive.SparseRat Archive.TransportCheck MovingCoreFrameData
open Archive.AnchorNormalization
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R] (c : MarkedEvaluation R)

def scaleUnit (s : Fin 16) (m : Fin 3) : Rˣ :=
  (val_unit c (weight s m).num (weight_num_unit s m)).unit *
    (val_unit c (weight s m).den (weight_den_unit s m)).unit⁻¹

theorem scaleUnit_val (s : Fin 16) (m : Fin 3) :
    (scaleUnit c s m : R)=scale c s m := by
  unfold scaleUnit scale fraction
  rw [Units.val_mul,IsUnit.unit_spec]

/-- Remove the section's product-one termwise scalings. This is
defined on arbitrary tuples, including infinitesimal deformations. -/
def normalized (z : Tuple (R:=R)) : Tuple (R:=R) :=
  rescale (transform (frame c) z)
    (fun s => (scaleUnit c s 0)⁻¹)
    (fun s => (scaleUnit c s 1)⁻¹)

theorem normalized_total (z : Tuple (R:=R))
    (hz : ∀ e, aggregate z e=aggregate (rawSection c) e)
    (e : Equation) :
    aggregate (normalized c z) e=aggregate (normSection c) e := by
  rw [normalized,aggregate_rescale]
  exact moving_total c z hz e

theorem normalized_section : normalized c (rawSection c)=normSection c := by
  funext s m i
  fin_cases m
  · change (↑(scaleUnit c s 0)⁻¹ : R)*
        (frame c 0).mulVec (rawSection c s 0) i=_
    rw [frame_binding,←scaleUnit_val c s 0,←mul_assoc]
    simp
  · change (↑(scaleUnit c s 1)⁻¹ : R)*
        (frame c 1).mulVec (rawSection c s 1) i=_
    rw [frame_binding,←scaleUnit_val c s 1,←mul_assoc]
    simp
  · change (↑((scaleUnit c s 0)⁻¹)⁻¹ : R)*
        (↑((scaleUnit c s 1)⁻¹)⁻¹ : R)*
        (frame c 2).mulVec (rawSection c s 2) i=_
    rw [inv_inv,inv_inv,scaleUnit_val,scaleUnit_val,frame_binding,
      ←mul_assoc,scale_product,one_mul]

theorem transform_mark_congr (z w : Tuple (R:=R))
    (h : ∀ s m i,c.residue (z s m i)=c.residue (w s m i))
    (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    c.residue (transform (frame c) z s m i)=
      c.residue (transform (frame c) w s m i) := by
  simp only [transform,Matrix.mulVec,dotProduct,map_sum,map_mul,h]

theorem normalized_mark (z : Tuple (R:=R))
    (h : ∀ s m i,c.residue (z s m i)=c.residue (rawSection c s m i))
    (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    c.residue (normalized c z s m i)=c.residue (normSection c s m i) := by
  rw [←normalized_section c]
  unfold normalized rescale
  split_ifs <;> simp only [map_mul,transform_mark_congr c z (rawSection c) h]

/-- Restoring an anchor whose residue is unchanged uses a multiplier
of residue one. This is valid in nonreduced marked rings as well. -/
theorem multiplier_residue_one (x y : R) (hx : IsUnit x) (hy : IsUnit y)
    (hm : c.residue x=c.residue y) :
    c.residue (multiplier x y hx hy : R)=1 := by
  have h := congrArg c.residue (multiplier_binding x y hx hy)
  rw [map_mul,←hm] at h
  exact mul_right_cancel₀ (hx.map c.residue).ne_zero
    (h.trans (one_mul _).symm)

theorem inverse_residue_one (u : Rˣ) (hu : c.residue (u : R)=1) :
    c.residue (↑u⁻¹ : R)=1 := by
  have h := congrArg c.residue (show (u : R)*(↑u⁻¹ : R)=1 by simp)
  simpa only [map_mul,map_one,hu,one_mul] using h

/-- Transport the actual tensor equations and restore any two
prescribed unit anchors with the correct normalized section mark.
The output has exactly the normalized marked coordinates. -/
theorem normalized_anchored (z : Tuple (R:=R))
    (hz : ∀ e,aggregate z e=aggregate (rawSection c) e)
    (hm : ∀ s m i,c.residue (z s m i)=c.residue (rawSection c s m i))
    (i j : Fin 16 → Fin 8) (v w : Fin 16 → R)
    (hv : ∀ s,IsUnit (v s)) (hw : ∀ s,IsUnit (w s))
    (hvm : ∀ s,c.residue (v s)=c.residue (normSection c s 0 (i s)))
    (hwm : ∀ s,c.residue (w s)=c.residue (normSection c s 1 (j s))) :
    ∃ z' : Tuple (R:=R),
      (∀ s,z' s 0 (i s)=v s) ∧
      (∀ s,z' s 1 (j s)=w s) ∧
      (∀ e,aggregate z' e=aggregate (normSection c) e) ∧
      (∀ s m k,c.residue (z' s m k)=c.residue (normSection c s m k)) := by
  let t := normalized c z
  have ht := normalized_mark c z hm
  have h0 (s : Fin 16) : IsUnit (t s 0 (i s)) := by
    apply c.reflect_unit
    rw [show c.residue (t s 0 (i s))=c.residue (v s) from
      (ht s 0 (i s)).trans (hvm s).symm]
    exact ((hv s).map c.residue).ne_zero
  have h1 (s : Fin 16) : IsUnit (t s 1 (j s)) := by
    apply c.reflect_unit
    rw [show c.residue (t s 1 (j s))=c.residue (w s) from
      (ht s 1 (j s)).trans (hwm s).symm]
    exact ((hw s).map c.residue).ne_zero
  let a := fun s => multiplier (t s 0 (i s)) (v s) (h0 s) (hv s)
  let b := fun s => multiplier (t s 1 (j s)) (w s) (h1 s) (hw s)
  have ha (s : Fin 16) : c.residue (a s : R)=1 :=
    multiplier_residue_one c _ _ _ _ ((ht s 0 (i s)).trans (hvm s).symm)
  have hb (s : Fin 16) : c.residue (b s : R)=1 :=
    multiplier_residue_one c _ _ _ _ ((ht s 1 (j s)).trans (hwm s).symm)
  refine ⟨rescale t a b,?_,?_,?_,?_⟩
  · intro s
    exact multiplier_binding _ _ _ _
  · intro s
    exact multiplier_binding _ _ _ _
  · intro e
    rw [aggregate_rescale]
    exact normalized_total c z hz e
  · intro s m k
    fin_cases m <;>
      simp [rescale,map_mul,ha,hb,inverse_residue_one c _ (ha s),
        inverse_residue_one c _ (hb s),ht,t]

end
end Brent.Paper2.Geometry.MovingCoreFrame
