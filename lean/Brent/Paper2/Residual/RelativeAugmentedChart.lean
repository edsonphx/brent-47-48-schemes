import Brent.Paper2.Residual.RationalReductionDualNumbers
import Brent.Paper2.Geometry.CyclicReceiverMinor
import Brent.Paper2.Residual.RationalPhysicalJacobianReduction
import Brent.Paper2.Residual.RelativeChartVariables
import Brent.Paper2.Residual.RelativePairChart
import Brent.Paper2.Geometry.ActualReceiverMinor

/-! Include the actual receiver five-minor as the 173rd coordinate.
Its augmented minor proves that the receiver-rank divisor is a
regular parameter of the actual relative pivot chart. No rational
arc or arbitrary transverse tangent is substituted for it. -/
namespace Brent.Paper2.Residual.RelativeAugmentedChart
open scoped BigOperators
open MvPowerSeries Brent.Formal
open Archive.AmbientChart.SeriesJets
open RelativePairChart (Mat pair packedTotal dual)
open Geometry.ActualReceiverMinor

variable {R : Type*} [CommRing R]
def receiver (f : Rat →+* R) (x : Fin 176 → R) :
    Matrix (Fin 8) (Fin 64) R :=
  fun i j => pair f x 0 i (Fin.ofNat 8 (j.val/8)) (Fin.ofNat 8 j.val)

def receiverMinor (f : Rat →+* R) (x : Fin 176 → R) : R :=
  minor (receiver f x)

/-- Outside the four retained coefficients, the original five-minor has an
identically zero last row even before taking its derivative. -/
theorem receiverMinor_dual_zero (p : Fin 176)
    (hp : p.val<64 ∨ 68≤p.val) :
    receiverMinor (Brent.Jets.constant Rat) (dual p)=0 := by
  unfold receiverMinor minor
  apply Matrix.det_eq_zero_of_row_eq_zero (4 : Fin 5)
  intro j
  change pair (Brent.Jets.constant Rat) (dual p) 0 0
    (Fin.ofNat 8 ((cols j).val/8)) (Fin.ofNat 8 (cols j).val)=0
  rw [RelativePairChart.initial_dual_slice_zero p hp]
  rfl

theorem map_receiver {S : Type*} [CommRing S]
    (f : Rat →+* R) (h : R →+* S) (x : Fin 176 → R) :
    (receiver f x).map h=receiver (h.comp f) (h ∘ x) := by
  ext i j
  exact congrFun (congrFun (RelativePairChart.map_pair f h x 0 i)
    (Fin.ofNat 8 (j.val/8))) (Fin.ofNat 8 j.val)

theorem map_minor {S : Type*} [CommRing S]
    (f : Rat →+* R) (h : R →+* S) (x : Fin 176 → R) :
    h (receiverMinor f x)=receiverMinor (h.comp f) (h ∘ x) := by
  rw [receiverMinor,minor,RingHom.map_det,RingHom.mapMatrix_apply]
  change ((receiver f x).map h).submatrix rows cols |>.det=_
  rw [map_receiver]
  rfl

theorem minor_zero : receiverMinor (RingHom.id Rat) 0=0 := by
  unfold receiverMinor minor
  apply Matrix.det_eq_zero_of_row_eq_zero (4 : Fin 5)
  intro j
  change pair (RingHom.id Rat) 0 0 0
    (Fin.ofNat 8 ((cols j).val/8)) (Fin.ofNat 8 (cols j).val)=0
  exact congrFun (congrFun
    (RelativePairChart.initial_slice_zero (RingHom.id Rat) 0 (by intro l; rfl))
    (Fin.ofNat 8 ((cols j).val/8))) (Fin.ofNat 8 (cols j).val)

def augCol (i : Aug) : Fin 176 := ⟨i.val,by omega⟩
def pairVar (j : Fin 176) : Vars :=
  if h : j.val<173 then Sum.inr ⟨j.val,h⟩
  else Sum.inl (Sum.inr ⟨j.val-173,by have := j.isLt; omega⟩)

theorem pairVar_aug (j : Aug) (l : Fin 176) :
    pairVar l=Sum.inr j ↔ l=augCol j := by
  unfold pairVar
  split
  · simp [augCol,Fin.ext_iff]
  · rename_i h
    simp only [Sum.inl_ne_inr,false_iff]
    intro he
    have hh := congrArg Fin.val he
    simp [augCol] at hh
    omega

noncomputable def x (j : Fin 176) : PS := X (pairVar j)
noncomputable def total : Fin 256 → PS := packedTotal C x
noncomputable def h : PS := receiverMinor C x

theorem mark_h : constantCoeff h=0 := by
  rw [h,map_minor]
  have hf : constantCoeff.comp (C : Rat →+* PS)=RingHom.id Rat := by ext q; simp
  have hx : constantCoeff ∘ x=0 := by funext i; simp [x]
  rw [hf,hx,minor_zero]

theorem total_mark (i : Fin 256) :
    constantCoeff (total i)=packedTotal (RingHom.id Rat) 0 i := by
  rw [total,RelativePairChart.map_total]
  congr 1
  · ext q; simp
  · funext j; simp [x]

/-- Last row is the actual receiver five-minor, rather than a
Schur expression with an implicit inverse. At the marked rank-four
receiver its derivative is det(pivot) times the Schur derivative. -/
def derivative : Matrix Aug Aug Rat :=
  fun i j => if hi : i.val<172 then
    RationalAnchor.physicalJac (ActualAnchor.selected ⟨i.val,hi⟩) (augCol j)
  else (receiverMinor (Brent.Jets.constant Rat) (dual (augCol j))).snd

local instance : Fact (Nat.Prime 3943) := ⟨by norm_num⟩
def scaledAugmented : Matrix Aug Aug (ZMod 3943) :=
  fun i j => if i.val<172 then ActualAnchor.augmentedMinor i j
    else ActualAnchor.schurPivot.det*ActualAnchor.augmentedMinor i j

/-- Every leading augmented row is the same original physical Jacobian
entry, including the additional column 172. -/
theorem derivative_physical_rows_binding (i : Fin 172) (j : Aug) :
    RationalReduction.good (p:=3943) (derivative i.castSucc j) ∧
      RationalReduction.red (p:=3943) (derivative i.castSucc j)=
        scaledAugmented i.castSucc j := by
  have hd : derivative i.castSucc j=
      RationalAnchor.physicalJac (ActualAnchor.selected i) (augCol j) := by
    simp only [derivative,dif_pos i.isLt]
  have hs : scaledAugmented i.castSucc j=
      ActualAnchor.physicalJac (ActualAnchor.selected i) (augCol j) := by
    simp only [scaledAugmented,if_pos i.isLt,ActualAnchor.augmentedMinor,
      ActualAnchor.cache_eq,Matrix.submatrix_apply,ActualAnchor.augmentedPhysical,
      dif_pos i.isLt,augCol]
  simp only [hd,hs]
  exact RationalAnchorReduction.physicalJac_binding _ _

/-- The leading block retains its original binding through the common
entrywise physical-Jacobian transport. -/
theorem derivative_leading_binding (i j : Fin 172) :
    RationalReduction.good (p:=3943) (derivative i.castSucc j.castSucc) ∧
      RationalReduction.red (p:=3943) (derivative i.castSucc j.castSucc)=
        scaledAugmented i.castSucc j.castSucc := by
  exact derivative_physical_rows_binding i j.castSucc

/-- All but the final eight selected rows belong to other output slices. -/
theorem derivative_border_zero (i : Fin 172) (hi : i.val<164) :
    derivative i.castSucc (Fin.last 172)=0 := by
  rw [derivative,dif_pos i.isLt]
  change RationalAnchor.physicalJac (ActualAnchor.selected i) (172 : Fin 176)=0
  apply RelativePairChart.physicalJac_augmented_column_zero
  exact (by decide : ∀ k : Fin 172, k.val<164 →
    (ActualAnchor.selected k).val/32≠7) i hi

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The unchanged literal augmented column vanishes on those same rows. -/
theorem scaledAugmented_border_zero (i : Fin 172) (hi : i.val<164) :
    scaledAugmented i.castSucc (Fin.last 172)=0 := by
  have hl : ∀ k : Fin 172, k.val<164 →
      ActualAnchor.lit k.castSucc (Fin.last 172)=0 := by decide +kernel
  have hz := hl i hi
  simp [scaledAugmented,i.isLt,ActualAnchor.augmented_eq_lit,hz]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The eight remaining entries in the original additional column. -/
theorem derivative_border_active_binding : ∀ l : Fin 8,
    let i : Fin 172 := ⟨164+l.val,by have := l.isLt; omega⟩
    RationalReduction.good (p:=3943) (derivative i.castSucc (Fin.last 172)) ∧
      RationalReduction.red (p:=3943) (derivative i.castSucc (Fin.last 172))=
        scaledAugmented i.castSucc (Fin.last 172) := by
  intro l
  exact derivative_physical_rows_binding
    ⟨164+l.val,by have := l.isLt; omega⟩ (Fin.last 172)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The additional original column, with the leading rows only. -/
theorem derivative_border_binding : ∀ i : Fin 172,
    RationalReduction.good (p:=3943) (derivative i.castSucc (Fin.last 172)) ∧
      RationalReduction.red (p:=3943) (derivative i.castSucc (Fin.last 172))=
        scaledAugmented i.castSucc (Fin.last 172) := by
  intro i
  exact derivative_physical_rows_binding i (Fin.last 172)

/-- The original zero slice forces every other characteristic-zero
five-minor derivative to vanish without evaluating a matrix inverse. -/
theorem derivative_final_row_zero (j : Aug) (hj : j.val<64 ∨ 68≤j.val) :
    derivative (Fin.last 172) j=0 := by
  rw [derivative,dif_neg (by decide : ¬(Fin.last 172).val<172)]
  rw [receiverMinor_dual_zero (augCol j) (by simpa only [augCol] using hj)]
  rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The unchanged literal modular row has the same four-coordinate support.
The physical-to-literal equality remains the original separate certificate. -/
theorem scaledAugmented_final_row_zero (j : Aug) (hj : j.val<64 ∨ 68≤j.val) :
    scaledAugmented (Fin.last 172) j=0 := by
  have hl : ∀ k : Aug, k.val<64 ∨ 68≤k.val →
      ActualAnchor.lit (Fin.last 172) k=0 := by decide +kernel
  have hz := hl j hj
  simp [scaledAugmented,ActualAnchor.augmented_eq_lit,hz]

private theorem receiver_entry_fst (p : Fin 176) (k : Fin 8) (i j : Fin 8) :
    (pair (Brent.Jets.constant Rat) (dual p) 0 k i j).fst=RationalAnchor.T 0 k i j := by
  have hf : (Brent.Jets.forget Rat).comp (Brent.Jets.constant Rat)=RingHom.id Rat := by
    ext q
    rfl
  have hx : (Brent.Jets.forget Rat) ∘ dual p=0 := by
    funext l
    rfl
  have h := RelativePairChart.map_pair (Brent.Jets.constant Rat)
    (Brent.Jets.forget Rat) (dual p) 0 k
  rw [hf,hx,RelativePairChart.pair_zero] at h
  exact congrFun (congrFun h i) j

private theorem receiver_entry_snd (p : Fin 88) (k : Fin 8) (i j : Fin 8) :
    (pair (Brent.Jets.constant Rat) (dual (RelativePairChart.index 0 p)) 0 k i j).snd=
      RationalAnchor.direction 0 p k i j := by
  have h := congrFun (congrFun (RelativePairChart.pair_dual_direction 0 0 p k) i) j
  simpa only [if_pos rfl,Matrix.map_apply] using h

/-- Both coefficients of every original receiver entry have admissible
denominators and bind to the original finite-field cyclic jet. -/
theorem receiver_jet_binding (p : Fin 88) (k : Fin 8) (l : Fin 64) :
    let a := receiver (Brent.Jets.constant Rat) (dual (RelativePairChart.index 0 p)) k l
    let b := cyclicJet p k l
    RationalReduction.good (p:=3943) a.fst ∧ RationalReduction.good (p:=3943) a.snd ∧
      RationalReduction.red (p:=3943) a.fst=b.fst ∧
      RationalReduction.red (p:=3943) a.snd=b.snd := by
  have h₀ := RationalAnchorReduction.slice_binding 0 k
    (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)
  have h₁ := RationalAnchorReduction.direction_binding 0 p k
    (Fin.ofNat 8 (l.val/8)) (Fin.ofNat 8 l.val)
  simpa only [receiver,cyclicJet,receiver_entry_fst,receiver_entry_snd,
    TrivSqZeroExt.fst_mk,TrivSqZeroExt.snd_mk] using
    And.intro h₀.1 (And.intro h₁.1 (And.intro h₀.2 h₁.2))

theorem receiverMinor_dual_binding (p : Fin 88) :
    RationalReduction.good (p:=3943)
      (receiverMinor (Brent.Jets.constant Rat) (dual (RelativePairChart.index 0 p))).snd ∧
      RationalReduction.red (p:=3943)
        (receiverMinor (Brent.Jets.constant Rat) (dual (RelativePairChart.index 0 p))).snd=
        (minor (cyclicJet p)).snd := by
  unfold receiverMinor minor
  apply RationalReduction.dual_det_snd_binding
  intro i j
  exact receiver_jet_binding p (rows i) (cols j)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The four original rational derivative entries follow from admissible
dual-number determinant transport and the small finite-field certificate. -/
theorem derivative_retained_row_binding : ∀ l : Fin 4,
    let j : Aug := ⟨64+l.val,by have := l.isLt; omega⟩
    RationalReduction.good (p:=3943) (derivative (Fin.last 172) j) ∧
      RationalReduction.red (p:=3943) (derivative (Fin.last 172) j)=
        scaledAugmented (Fin.last 172) j := by
  intro l
  let p : Fin 88 := ⟨64+l.val,by have := l.isLt; omega⟩
  let j : Aug := ⟨64+l.val,by have := l.isLt; omega⟩
  have hi : RelativePairChart.index 0 p=augCol j := by
    apply Fin.ext
    simp [RelativePairChart.index,p,augCol,j]
  have hv := cyclic_jet_binding l
  change (minor (cyclicJet p)).snd=
    ActualAnchor.schurPivot.det*ActualAnchor.augmentedMinor (Fin.last 172) j at hv
  have hb := receiverMinor_dual_binding p
  simp only [hi,hv] at hb
  have hh : ¬(Fin.last 172).val<172 := by decide
  simpa only [derivative,dif_neg hh,scaledAugmented,if_neg hh] using hb

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The derivative of the original receiver five-minor at all original columns. -/
theorem derivative_final_row_binding : ∀ j : Aug,
    RationalReduction.good (p:=3943) (derivative (Fin.last 172) j) ∧
      RationalReduction.red (p:=3943) (derivative (Fin.last 172) j)=
        scaledAugmented (Fin.last 172) j := by
  intro j
  by_cases hz : j.val<64 ∨ 68≤j.val
  · rw [derivative_final_row_zero j hz,scaledAugmented_final_row_zero j hz]
    exact ⟨RationalReduction.good_zero, RationalReduction.red_zero⟩
  · let l : Fin 4 := ⟨j.val-64,by omega⟩
    have he : (⟨64+l.val,by have := l.isLt; omega⟩ : Aug)=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hl := derivative_retained_row_binding l
    dsimp only at hl
    rw [he] at hl
    exact hl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem derivative_binding : ∀ i j : Aug,
    RationalReduction.good (p:=3943) (derivative i j) ∧
      RationalReduction.red (p:=3943) (derivative i j)=scaledAugmented i j := by
  intro i j
  by_cases hi : i.val<172
  · let i' : Fin 172 := ⟨i.val,hi⟩
    have hei : i'.castSucc=i := Fin.ext rfl
    by_cases hj : j.val<172
    · let j' : Fin 172 := ⟨j.val,hj⟩
      have hej : j'.castSucc=j := Fin.ext rfl
      rw [← hei, ← hej]
      exact derivative_leading_binding i' j'
    · have hej : j=Fin.last 172 := by
        apply Fin.ext
        change j.val=172
        have := j.isLt
        omega
      rw [← hei, hej]
      exact derivative_border_binding i'
  · have hei : i=Fin.last 172 := by
      apply Fin.ext
      change i.val=172
      have := i.isLt
      omega
    rw [hei]
    exact derivative_final_row_binding j

theorem scaled_unit : scaledAugmented.det≠0 := by
  let d : Aug → ZMod 3943 := fun i =>
    if i.val<172 then 1 else ActualAnchor.schurPivot.det
  have hd : ∀ i, d i≠0 := by
    intro i
    unfold d
    split
    · exact one_ne_zero
    · rw [ActualAnchor.schur_minor]
      decide
  have hm : scaledAugmented=Matrix.diagonal d*ActualAnchor.augmentedMinor := by
    ext i j
    simp [scaledAugmented,d,Matrix.diagonal_mul]
    split <;> simp
  rw [hm,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => hd i))
    ActualAnchor.augmented_minor_ne_zero

theorem derivative_unit : IsUnit derivative.det :=
  (RationalReduction.det_nonzero_of_binding derivative scaledAugmented
    derivative_binding scaled_unit).isUnit

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem dual_total_binding : ∀ i j : Aug, ∀ hi : i.val<172,
    (packedTotal (Brent.Jets.constant Rat) (dual (augCol j))
      (ActualAnchor.selected ⟨i.val,hi⟩)).snd=
        RationalAnchor.physicalJac (ActualAnchor.selected ⟨i.val,hi⟩) (augCol j) := by
  intro i j hi
  exact RelativePairChart.packedTotal_dual_eq_physicalJac
    (ActualAnchor.selected ⟨i.val,hi⟩) (augCol j)

theorem jet_vars (j : Aug) :
    jet (Sum.inr j : Vars) ∘ x=dual (augCol j) := by
  funext l
  ext
  · simp [x,dual]
  · simp [x,dual,first_X,eq_comm,pairVar_aug]

theorem jet_const (j : Aug) :
    (jet (Sum.inr j : Vars)).comp (C : Rat →+* PS)=Brent.Jets.constant Rat := by
  ext q
  exact jet_C _ q

theorem total_first (i j : Aug) (hi : i.val<172) :
    first (Sum.inr j : Vars) (total (ActualAnchor.selected ⟨i.val,hi⟩))=
      derivative i j := by
  have hh := RelativePairChart.map_total C (jet (Sum.inr j : Vars)) x
    (ActualAnchor.selected ⟨i.val,hi⟩)
  rw [jet_const,jet_vars] at hh
  unfold derivative
  rw [dif_pos hi]
  exact (congrArg (fun v : DualNumber Rat => v.snd) hh).trans
    (dual_total_binding i j hi)

theorem h_first (i j : Aug) (hi : ¬i.val<172) :
    first (Sum.inr j : Vars) h=derivative i j := by
  have hh := map_minor C (jet (Sum.inr j : Vars)) x
  rw [jet_const,jet_vars] at hh
  unfold derivative
  rw [dif_neg hi]
  exact congrArg (fun v : DualNumber Rat => v.snd) hh

/-- A varying base total has only the six base variables. The
augmented coordinate inverse is therefore controlled by the actual
173-square rational derivative, independently of its base jets. -/
noncomputable def coordinates (target : Fin 256 → PS) : Vars → PS :=
  Sum.elim (fun j => X (Sum.inl j))
    (fun i => if hi : i.val<172 then
      total (ActualAnchor.selected ⟨i.val,hi⟩)-
        target (ActualAnchor.selected ⟨i.val,hi⟩)
      else h)

theorem coordinates_mark (target : Fin 256 → PS)
    (ht : ∀ i, constantCoeff (target i)=packedTotal (RingHom.id Rat) 0 i) :
    ∀ i, constantCoeff (coordinates target i)=0 := by
  intro i
  cases i with
  | inl i => simp [coordinates]
  | inr i =>
    by_cases hi : i.val<172
    · simp [coordinates,hi,total_mark,ht]
    · simp [coordinates,hi,mark_h]

theorem normal_linear (target : Fin 256 → PS)
    (ht : ∀ i j, first (Sum.inr j : Vars) (target i)=0)
    (i j : Aug) :
    linPart (coordinates target) (Sum.inr i) (Sum.inr j)=derivative i j := by
  change first (Sum.inr j : Vars) (coordinates target (Sum.inr i))=_
  by_cases hi : i.val<172
  · simp only [coordinates,Sum.elim_inr,dif_pos hi,first,map_sub]
    rw [show coeff (Finsupp.single (Sum.inr j : Vars) 1)
      (target (ActualAnchor.selected ⟨i.val,hi⟩))=0 from ht _ _,sub_zero]
    exact total_first i j hi
  · simp only [coordinates,Sum.elim_inr,dif_neg hi]
    exact h_first i j hi

theorem linear_unit (target : Fin 256 → PS)
    (ht : ∀ i j, first (Sum.inr j : Vars) (target i)=0) :
    IsUnit (linPart (coordinates target)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply sub_eq_zero.mp
  let w := u-v
  have hw : (linPart (coordinates target)).mulVec w=0 := by
    rw [show w=u-v from rfl,Matrix.mulVec_sub,huv,sub_self]
  have hfree (i : Free) : w (Sum.inl i)=0 := by
    have hh := congrFun hw (Sum.inl i)
    simpa [coordinates,linPart,Matrix.mulVec,dotProduct,coeff_X,
      Finsupp.single_left_inj one_ne_zero,eq_comm] using hh
  have hn : derivative.mulVec (fun j => w (Sum.inr j))=0 := by
    funext i
    have hh := congrFun hw (Sum.inr i)
    simpa [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,hfree,
      normal_linear target ht] using hh
  have hn' := Closure.mulVec_zero_of_unit_det derivative derivative_unit _ hn
  funext i
  cases i with
  | inl i => exact hfree i
  | inr i => exact congrFun hn' i

noncomputable def chart (target : Fin 256 → PS)
    (hm : ∀ i, constantCoeff (target i)=packedTotal (RingHom.id Rat) 0 i)
    (ht : ∀ i j, first (Sum.inr j : Vars) (target i)=0) : PS ≃+* PS :=
  RingEquiv.ofBijective
    (substAlgHom (hasSubst_of_constantCoeff_zero (coordinates_mark target hm))).toRingHom
    (subst_bijective (coordinates_mark target hm) (linear_unit target ht))

theorem chart_X (target : Fin 256 → PS) (hm ht) (i : Vars) :
    chart target hm ht (X i)=coordinates target i :=
  substAlgHom_X _ i

end Brent.Paper2.Residual.RelativeAugmentedChart
