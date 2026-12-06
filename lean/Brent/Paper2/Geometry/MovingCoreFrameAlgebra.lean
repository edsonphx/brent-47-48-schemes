import Brent.Paper2.Geometry.MovingCoreFrameChecks
import Brent.Paper2.Archive.SectionBinding.Certified
import Brent.Paper2.Archive.AnchorNormalization

/-! Evaluate the certified moving identities in the marked ring itself.
In particular no cancellation of a merely nonzero element of a
possibly nonreduced ring is used: every cancellation is by a unit. -/
namespace Brent.Paper2.Geometry.MovingCoreFrame
open Archive.SparseRat Archive.TransportCheck
open MovingCoreFrameData
open scoped BigOperators

set_option maxHeartbeats 0

variable {R : Type*} [CommRing R]

structure MarkedEvaluation (R : Type*) [CommRing R] where
  E : P 6 →+* R
  residue : R →+* Rat
  marked : ∀ p : Poly, residue (E (denote p))=mark p
  reflect_unit : ∀ a : R, residue a≠0 → IsUnit a

variable (c : MarkedEvaluation R)

noncomputable def val (p : Poly) : R := c.E (denote p)

theorem val_unit (p : Poly) (h : mark p≠0) : IsUnit (val c p) :=
  c.reflect_unit _ (by rw [val,c.marked]; exact h)

noncomputable def fraction (n d : Poly) (h : mark d≠0) : R :=
  val c n * (↑(val_unit c d h).unit⁻¹ : R)

theorem fraction_binding (n d : Poly) (h : mark d≠0) :
    val c d * fraction c n d h=val c n := by
  unfold fraction
  rw [← (val_unit c d h).unit_spec]
  calc
    _ = (val c n)*((↑(val_unit c d h).unit : R)*
        (↑(val_unit c d h).unit⁻¹ : R)) := by ring
    _ = _ := by simp

theorem fraction_mark (n d : Poly) (h : mark d≠0) :
    c.residue (fraction c n d h)=mark n/mark d := by
  have he := congrArg c.residue (fraction_binding c n d h)
  simp only [map_mul,val,c.marked] at he
  apply mul_left_cancel₀ h
  rw [he,mul_comm (mark d),div_mul_cancel₀ _ h]

noncomputable def rawSection (s : Fin 16) (m : Fin 3) (i : Fin 8) : R :=
  fraction c (vecNum (rawVector s m) i) (rawVector s m).den (raw_den_unit s m)

noncomputable def normSection (s : Fin 16) (m : Fin 3) (i : Fin 8) : R :=
  fraction c (vecNum (normVector s m) i) (normVector s m).den (norm_den_unit s m)

noncomputable def frame (m : Fin 3) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => fraction c (matNum (frameMatrix m) i j) (frameMatrix m).den (frame_den_unit m)

noncomputable def inverse (m : Fin 3) : Matrix (Fin 8) (Fin 8) R :=
  fun i j => fraction c (matNum (inverseMatrix m) i j) (inverseMatrix m).den (inverse_den_unit m)

noncomputable def scale (s : Fin 16) (m : Fin 3) : R :=
  fraction c (weight s m).num (weight s m).den (weight_den_unit s m)

noncomputable def rawEval : MvPolynomial (Fin 5) Rat →+* R :=
  c.E.comp (MvPolynomial.rename Fin.castSucc)

theorem raw_binding (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    rawEval c (ActualCore.den (s,MarkedCoreFrameBridge.rawMode m,i)) *
      rawSection c s m i =
      rawEval c (ActualCore.num (s,MarkedCoreFrameBridge.rawMode m,i)) := by
  let a := (rawPair s m i).1
  let b := (rawPair s m i).2
  let v := rawVector s m
  have h := raw_identity s m i
  change denote v.den*denote (raw a).num*denote (raw b).den =
    denote (vecNum v i)*denote (raw b).num*denote (raw a).den at h
  rw [raw_dictionary_binding,raw_dictionary_binding] at h
  have he := congrArg c.E h
  simp only [map_mul] at he
  change val c v.den * (val c (raw a).den*rawEval c (ActualCore.poly a)) *
      val c (raw b).den =
    val c (vecNum v i) * (val c (raw b).den*rawEval c (ActualCore.poly b)) *
      val c (raw a).den at he
  have h1 : val c v.den*rawEval c (ActualCore.poly a)=
      val c (vecNum v i)*rawEval c (ActualCore.poly b) := by
    apply ((val_unit c (raw a).den (raw_dictionary_den_unit a)).mul
      (val_unit c (raw b).den (raw_dictionary_den_unit b))).mul_left_cancel
    calc
      _ = val c v.den*(val c (raw a).den*rawEval c (ActualCore.poly a))*
            val c (raw b).den := by ring
      _ = _ := he
      _ = _ := by ring
  change rawEval c (ActualCore.poly b)*rawSection c s m i=
    rawEval c (ActualCore.poly a)
  apply (val_unit c v.den (raw_den_unit s m)).mul_left_cancel
  calc
    _ = rawEval c (ActualCore.poly b)*(val c v.den*rawSection c s m i) := by ring
    _ = rawEval c (ActualCore.poly b)*val c (vecNum v i) := by
      rw [rawSection,fraction_binding]
    _ = _ := by rw [mul_comm,←h1]

theorem norm_binding (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    val c (Archive.NormalizedSection.den (Archive.NormalizedSection.factor s m i)) *
      normSection c s m i =
    val c (Archive.NormalizedSection.num (Archive.NormalizedSection.factor s m i)) := by
  have h := congrArg c.E (norm_identity s m i)
  simp only [map_mul] at h
  apply (val_unit c (normVector s m).den (norm_den_unit s m)).mul_left_cancel
  calc
    _ = val c (Archive.NormalizedSection.den (Archive.NormalizedSection.factor s m i)) *
      (val c (normVector s m).den * normSection c s m i) := by ring
    _ = _ := by rw [normSection,fraction_binding]; exact (by
      simpa [val,mul_comm] using h.symm)

theorem frame_binding (s : Fin 16) (m : Fin 3) (i : Fin 8) :
    (frame c m).mulVec (rawSection c s m) i =
      scale c s m * normSection c s m i := by
  let df := val c (frameMatrix m).den
  let dr := val c (rawVector s m).den
  let dn := val c (normVector s m).den
  let dw := val c (weight s m).den
  have hf (j : Fin 8) : df*frame c m i j=val c (matNum (frameMatrix m) i j) :=
    fraction_binding c _ _ _
  have hr (j : Fin 8) : dr*rawSection c s m j=val c (vecNum (rawVector s m) j) :=
    fraction_binding c _ _ _
  have hn : dn*normSection c s m i=val c (vecNum (normVector s m) i) :=
    fraction_binding c _ _ _
  have hw : dw*scale c s m=val c (weight s m).num :=
    fraction_binding c _ _ _
  have he := congrArg c.E (moving_identity s m i)
  simp only [map_mul,map_sum] at he
  change (∑ j : Fin 8, val c (matNum (frameMatrix m) i j)*
    val c (vecNum (rawVector s m) j))*dn*dw =
    df*dr*val c (weight s m).num*val c (vecNum (normVector s m) i) at he
  apply ((((val_unit c _ (frame_den_unit m)).mul (val_unit c _ (raw_den_unit s m))).mul
    (val_unit c _ (norm_den_unit s m))).mul (val_unit c _ (weight_den_unit s m))).mul_left_cancel
  change df*dr*dn*dw*((frame c m).mulVec (rawSection c s m) i)=_
  calc
    _ = (∑ j : Fin 8,(df*frame c m i j)*(dr*rawSection c s m j))*dn*dw := by
      simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = _ := by simp only [hf,hr]; exact he
    _ = df*dr*dn*dw*(scale c s m*normSection c s m i) := by rw [←hw,←hn]; ring

theorem scale_product (s : Fin 16) :
    scale c s 0*scale c s 1*scale c s 2=1 := by
  have h := congrArg c.E (scale_identity s)
  simp [Fin.prod_univ_succ] at h
  have h' : val c (weight s 0).num*val c (weight s 1).num*val c (weight s 2).num =
      val c (weight s 0).den*val c (weight s 1).den*val c (weight s 2).den := by
    simpa [val,mul_assoc] using h
  apply (((val_unit c _ (weight_den_unit s 0)).mul
    (val_unit c _ (weight_den_unit s 1))).mul
    (val_unit c _ (weight_den_unit s 2))).mul_left_cancel
  calc
    _ = (val c (weight s 0).den*scale c s 0)*
      (val c (weight s 1).den*scale c s 1)*
      (val c (weight s 2).den*scale c s 2) := by ring
    _ = _ := by simp only [scale,fraction_binding]; simpa using h'

theorem matrix_inverse (b : Bool) (m : Fin 3) :
    (if b then inverse c m else frame c m)*
      (if b then frame c m else inverse c m)=1 := by
  let a := if b then inverseMatrix m else frameMatrix m
  let d := if b then frameMatrix m else inverseMatrix m
  have ha : mark a.den≠0 := by cases b <;> simp [a,frame_den_unit,inverse_den_unit]
  have hd : mark d.den≠0 := by cases b <;> simp [d,frame_den_unit,inverse_den_unit]
  have hA (i j : Fin 8) : val c a.den*(if b then inverse c m else frame c m) i j =
      val c (matNum a i j) := by
    cases b <;> simp [a,inverse,frame,fraction_binding]
  have hD (i j : Fin 8) : val c d.den*(if b then frame c m else inverse c m) i j =
      val c (matNum d i j) := by
    cases b <;> simp [d,inverse,frame,fraction_binding]
  ext i j
  apply ((val_unit c _ ha).mul (val_unit c _ hd)).mul_left_cancel
  have h := congrArg c.E (inverse_identity b m i j)
  change c.E (∑ k : Fin 8,denote (matNum a i k)*denote (matNum d k j)) =
    c.E (if i=j then denote a.den*denote d.den else 0) at h
  simp only [map_sum,map_mul] at h
  calc
    _ = ∑ k : Fin 8,
        (val c a.den*(if b then inverse c m else frame c m) i k)*
        (val c d.den*(if b then frame c m else inverse c m) k j) := by
      rw [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = _ := by
      simp only [hA,hD]
      by_cases hij : i=j <;>
        simpa [hij,Matrix.one_apply,val] using h

theorem inverse_left (m : Fin 3) : inverse c m*frame c m=1 :=
  matrix_inverse c true m

theorem inverse_right (m : Fin 3) : frame c m*inverse c m=1 :=
  matrix_inverse c false m

/-- Exact equality between the section tensor and the target of every
actual raw core residual. -/
theorem raw_total_binding (e : Equation) :
    rawEval c (ActualCore.targetDen e) *
      Archive.AnchorNormalization.aggregate (rawSection c) e =
    rawEval c (ActualCore.targetNum e) := by
  simp only [ActualCore.targetDen,ActualCore.targetNum,map_prod,map_sum,map_mul]
  symm
  apply ActualCore.cleared_sum
  intro s
  simp only [ActualCore.termNum,ActualCore.termDen,map_mul,
    Archive.AnchorNormalization.aggregate]
  have h0 := raw_binding c s 0 e.1
  have h1 := raw_binding c s 1 e.2.1
  have h2 := raw_binding c s 2 e.2.2
  change rawEval c (ActualCore.den (s,.u,e.1))*rawSection c s 0 e.1 =
    rawEval c (ActualCore.num (s,.u,e.1)) at h0
  change rawEval c (ActualCore.den (s,.v,e.2.1))*rawSection c s 1 e.2.1 =
    rawEval c (ActualCore.num (s,.v,e.2.1)) at h1
  change rawEval c (ActualCore.den (s,.w,e.2.2))*rawSection c s 2 e.2.2 =
    rawEval c (ActualCore.num (s,.w,e.2.2)) at h2
  rw [←h0,←h1,←h2]
  ring

abbrev Tuple := Archive.AnchorNormalization.Tuple R

noncomputable def transform (M : Fin 3 → Matrix (Fin 8) (Fin 8) R)
    (z : Tuple) : Tuple :=
  fun s m => (M m).mulVec (z s m)

noncomputable def tensorTransform (M : Fin 3 → Matrix (Fin 8) (Fin 8) R)
    (t : Equation → R) (e : Equation) : R :=
  ∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,
    M 0 e.1 i*M 1 e.2.1 j*M 2 e.2.2 k*t (i,j,k)

theorem aggregate_transform (M : Fin 3 → Matrix (Fin 8) (Fin 8) R)
    (z : Tuple) (e : Equation) :
    Archive.AnchorNormalization.aggregate (transform M z) e =
      tensorTransform M (Archive.AnchorNormalization.aggregate z) e := by
  unfold Archive.AnchorNormalization.aggregate transform tensorTransform
  simp only [Matrix.mulVec,dotProduct,Finset.sum_mul,Finset.mul_sum]
  -- Product expansion orders the left coordinates as k,j,i. Keep
  -- each index explicit while moving the summand index to the inside.
  let f (s : Fin 16) (i j k : Fin 8) : R :=
    (M 0 e.1 i*z s 0 i)*(M 1 e.2.1 j*z s 1 j)*(M 2 e.2.2 k*z s 2 k)
  change (∑ s : Fin 16,∑ k : Fin 8,∑ j : Fin 8,∑ i : Fin 8,f s i j k)=_
  calc
    _ = ∑ k : Fin 8,∑ s : Fin 16,∑ j : Fin 8,∑ i : Fin 8,f s i j k := by
      exact Finset.sum_comm
    _ = ∑ k : Fin 8,∑ j : Fin 8,∑ s : Fin 16,∑ i : Fin 8,f s i j k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact Finset.sum_comm
    _ = ∑ k : Fin 8,∑ j : Fin 8,∑ i : Fin 8,∑ s : Fin 16,f s i j k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      exact Finset.sum_comm
    _ = ∑ k : Fin 8,∑ i : Fin 8,∑ j : Fin 8,∑ s : Fin 16,f s i j k := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact Finset.sum_comm
    _ = ∑ i : Fin 8,∑ k : Fin 8,∑ j : Fin 8,∑ s : Fin 16,f s i j k := by
      exact Finset.sum_comm
    _ = ∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,∑ s : Fin 16,f s i j k := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      refine Finset.sum_congr rfl (fun k _ => ?_)
      refine Finset.sum_congr rfl (fun s _ => ?_)
      dsimp only [f]
      ring

theorem section_transform (e : Equation) :
    Archive.AnchorNormalization.aggregate (transform (frame c) (rawSection c)) e =
      Archive.AnchorNormalization.aggregate (normSection c) e := by
  unfold Archive.AnchorNormalization.aggregate transform
  apply Finset.sum_congr rfl
  intro s hs
  rw [frame_binding,frame_binding,frame_binding]
  calc
    _ = (scale c s 0*scale c s 1*scale c s 2)*
      (normSection c s 0 e.1*normSection c s 1 e.2.1*normSection c s 2 e.2.2) := by ring
    _ = _ := by rw [scale_product,one_mul]

/-- All moving equations transfer simultaneously, for arbitrary factors
with the correct raw aggregate; the section is used only to identify
the target. The statement holds with nilpotents. -/
theorem moving_total (z : Tuple)
    (hz : ∀ e, Archive.AnchorNormalization.aggregate z e =
      Archive.AnchorNormalization.aggregate (rawSection c) e) (e : Equation) :
    Archive.AnchorNormalization.aggregate (transform (frame c) z) e =
      Archive.AnchorNormalization.aggregate (normSection c) e := by
  rw [aggregate_transform]
  simp_rw [hz]
  rw [←aggregate_transform,section_transform]

end Brent.Paper2.Geometry.MovingCoreFrame
