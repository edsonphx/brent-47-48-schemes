import Brent.Paper2.Residual.RelativeParameter

/-! Bind the supplied rational normal to the actual pair chart.
The normal descends to the ten-dimensional pivot hull because it
annihilates all 172 selected equations. It also annihilates every
omitted equation, which forces the divided error to have zero mark.
The first jets here are used only for normalizations and marks. -/
namespace Brent.Paper2.Residual.RelativeNormal
open scoped BigOperators
open MvPowerSeries Brent.Formal
open RelativeAugmentedChart
open RelativePivotHull (Hull HullVars keep project)
open Archive.AmbientChart.SeriesJets (first first_mul first_C first_X)
open Spectral.TransferJacobian (row col)
open RationalAnchor (I T normal normalVector)
open RelativeParameter (normalScale parameter)

section Jet
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def directional (v : σ → Rat) (f : MvPowerSeries σ Rat) : Rat :=
  ∑ i, v i*first i f

def weightedJet (v : σ → Rat) : MvPowerSeries σ Rat →+* DualNumber Rat where
  toFun f := ⟨constantCoeff f,directional v f⟩
  map_zero' := by ext <;> simp [directional,first]
  map_one' := by ext <;> simp [directional,first,coeff_one,Finsupp.single_eq_zero]
  map_add' f g := by
    ext <;> simp [directional,first,mul_add,Finset.sum_add_distrib]
  map_mul' f g := by
    ext
    · exact map_mul constantCoeff f g
    · simp only [directional,first_mul,DualNumber.snd_mul]
      simp [mul_add,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,
        mul_assoc,mul_left_comm,mul_comm,add_comm]

@[simp] theorem weightedJet_fst (v : σ → Rat) (f : MvPowerSeries σ Rat) :
    (weightedJet v f).fst=constantCoeff f := rfl
@[simp] theorem weightedJet_snd (v : σ → Rat) (f : MvPowerSeries σ Rat) :
    (weightedJet v f).snd=directional v f := rfl
@[simp] theorem weightedJet_C (v : σ → Rat) (q : Rat) :
    weightedJet v (C q)=Brent.Jets.constant Rat q := by
  ext <;> simp [weightedJet,directional,first_C,Brent.Jets.constant]
@[simp] theorem weightedJet_X (v : σ → Rat) (i : σ) :
    weightedJet v (X i)=⟨0,v i⟩ := by
  ext <;> simp [weightedJet,directional,first_X,mul_ite]

end Jet

/-- The 176 velocities in the genuine reference/generator/weight
coordinates. The last 24 in each aggregate are the actual pair
pivot corrections, not independent fitted slice velocities. -/
def pairVelocity (j : Fin 176) : Rat :=
  let g := Fin.ofNat 2 (j.val/88)
  let l := Fin.ofNat 88 j.val
  if l.val<32 then RationalAnchor.sign g*normalVector (Fin.ofNat 64 l.val)
  else if l.val<64 then
    let i := Fin.ofNat 32 l.val
    RationalAnchor.dGen normalVector g (row i) (col 1 i)
  else
    let k := RationalAnchor.retained (Fin.ofNat 6 ((l.val-64)/4))
    RationalAnchor.correction normalVector k
      (Fin.ofNat 8 (4*g.val+(l.val-64)%4))

def dualNormal (j : Fin 176) : DualNumber Rat := ⟨0,pairVelocity j⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem pair_jet_binding : ∀ g : Fin 2, ∀ k i j : I,
    RelativePairChart.pair (Brent.Jets.constant Rat) dualNormal g k i j=
      (⟨T g k i j,normal g k i j⟩ : DualNumber Rat) := by decide +kernel

def ambientDirection : Vars → Rat :=
  Sum.elim (Sum.elim (fun _ => 0)
    (fun j => pairVelocity ⟨173+j.val,by omega⟩))
    (fun j => pairVelocity (augCol j))

theorem direction_pair (j : Fin 176) :
    ambientDirection (pairVar j)=pairVelocity j := by
  unfold pairVar
  split
  · rfl
  · change pairVelocity ⟨173+(j.val-173),by omega⟩=pairVelocity j
    congr 1
    apply Fin.ext
    omega

def ambientJet : PS →+* DualNumber Rat := weightedJet ambientDirection

theorem ambientJet_const :
    ambientJet.comp (C : Rat →+* PS)=Brent.Jets.constant Rat := by
  ext q
  exact weightedJet_C _ q

theorem ambientJet_pair : ambientJet ∘ x=dualNormal := by
  funext j
  change weightedJet ambientDirection (X (pairVar j))=_
  rw [weightedJet_X,direction_pair]
  rfl

theorem total_snd (i : Fin 256) : (ambientJet (total i)).snd=0 := by
  rw [total,RelativePairChart.map_total,ambientJet_const,ambientJet_pair]
  let k := Fin.ofNat 8 (i.val/32)
  let j := Fin.ofNat 32 i.val
  change
    (RelativePairChart.pair (Brent.Jets.constant Rat) dualNormal 0 k
      (row j) (col (RationalAnchor.parity k) j)).snd+
    (RelativePairChart.pair (Brent.Jets.constant Rat) dualNormal 1 k
      (row j) (col (RationalAnchor.parity k) j)).snd=0
  rw [pair_jet_binding,pair_jet_binding]
  exact RationalAnchor.total_normal_zero k (row j) (col (RationalAnchor.parity k) j)

theorem target_first_vertical (i : Fin 256) (j : Fin 3) :
    first (Sum.inl (Sum.inr j) : Vars) (RelativeTarget.target i)=0 := by
  unfold first RelativeTarget.target
  rw [coeff_single_subst RelativeTarget.baseIn_zero]
  simp [RelativeTarget.baseIn,coeff_X,Finsupp.single_left_inj one_ne_zero]

theorem target_snd (i : Fin 256) :
    (ambientJet (RelativeTarget.target i)).snd=0 := by
  change directional ambientDirection (RelativeTarget.target i)=0
  simp [directional,Fintype.sum_sum_type,ambientDirection,target_first_vertical,
    RelativeTarget.target_normal]

theorem receiver_snd : (ambientJet h).snd=normalScale := by
  rw [h,map_minor,ambientJet_const,ambientJet_pair]
  have hm : receiver (Brent.Jets.constant Rat) dualNormal=
      RelativeParameter.markedJet := by
    ext i j
    exact pair_jet_binding 0 i (Fin.ofNat 8 (j.val/8)) (Fin.ofNat 8 j.val)
  rw [receiverMinor,hm]
  rfl

theorem residual_jet_zero (i : Fin 256) :
    ambientJet (total i-RelativeTarget.target i)=0 := by
  apply TrivSqZeroExt.ext
  · change constantCoeff (total i-RelativeTarget.target i)=0
    rw [map_sub,total_mark,RelativeTarget.target_mark,sub_self]
  · rw [map_sub]
    change (ambientJet (total i)).snd-
      (ambientJet (RelativeTarget.target i)).snd=0
    rw [total_snd,target_snd,sub_self]

noncomputable def E : PS ≃+* PS :=
  chart RelativeTarget.target RelativeTarget.target_mark RelativeTarget.target_normal

theorem omitted_coordinate (i : Vars) (hi : i∉Set.range keep) :
    ambientJet (E (X i))=0 := by
  rw [E,chart_X]
  cases i with
  | inl i => exact (hi ⟨Sum.inl i,rfl⟩).elim
  | inr j =>
    have hj : j.val<172 := by
      by_contra hn
      have he : j=(172 : Aug) := by
        apply Fin.ext
        have hj' := j.isLt
        change j.val=172
        omega
      exact hi ⟨Sum.inr 0,by simpa [keep] using congrArg Sum.inr he.symm⟩
    simpa [coordinates,hj] using residual_jet_zero (ActualAnchor.selected ⟨j.val,hj⟩)

theorem kernel_le :
    RingHom.ker project≤RingHom.ker (ambientJet.comp E.toRingHom) := by
  rw [RelativePivotHull.project,ker_killCompl]
  apply Ideal.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact omitted_coordinate i hi

/-- Lift the supplied normal through the very same coordinate
inverse used to define the ten-variable pivot hull. -/
noncomputable def hullJet : Hull →+* DualNumber Rat :=
  (ambientJet.comp E.toRingHom).comp (rename keep).toRingHom

theorem hullJet_solution (p : PS) :
    hullJet (RelativeTarget.solution p)=ambientJet p := by
  let q := E.symm p
  have hq : q-rename keep (project q)∈RingHom.ker project := by
    change project (q-rename keep (project q))=0
    rw [map_sub,show project (rename keep (project q))=project q from
      killCompl_rename_app (project q),sub_self]
  have hk := kernel_le hq
  change ambientJet (E (q-rename keep (project q)))=0 at hk
  rw [map_sub,map_sub,show E q=p from E.apply_symm_apply p] at hk
  exact (sub_eq_zero.mp hk).symm

theorem project_mark (p : PS) : constantCoeff (project p)=constantCoeff p := by
  simp only [← coeff_zero_eq_constantCoeff_apply,RelativePivotHull.project,
    RingHom.coe_coe,coeff_killCompl,Finsupp.embDomain_zero]

theorem E_mark (p : PS) : constantCoeff (E p)=constantCoeff p := by
  let a := coordinates RelativeTarget.target
  have ha := coordinates_mark RelativeTarget.target RelativeTarget.target_mark
  have hz := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha
    (show constantCoeff (p-C (constantCoeff p))=0 by simp)
  rw [subst_sub (hasSubst_of_constantCoeff_zero ha),map_sub,
    subst_C (hasSubst_of_constantCoeff_zero ha)] at hz
  simpa [E,chart] using sub_eq_zero.mp hz

theorem solution_mark (p : PS) :
    constantCoeff (RelativeTarget.solution p)=constantCoeff p := by
  change constantCoeff (project (E.symm p))=_
  rw [project_mark,← E_mark (E.symm p),E.apply_symm_apply]

theorem hullJet_fst (p : Hull) : (hullJet p).fst=constantCoeff p := by
  obtain ⟨q,rfl⟩ := RelativePivotHull.solution_surjective RelativeTarget.target
    RelativeTarget.target_mark RelativeTarget.target_normal p
  rw [hullJet_solution,solution_mark]
  rfl

theorem solution_C (q : Rat) :
    RelativeTarget.solution (C q)=C q := by
  have hC : E (C q)=C q := by
    change subst (coordinates RelativeTarget.target) (C q)=C q
    exact subst_C (hasSubst_of_constantCoeff_zero
      (coordinates_mark RelativeTarget.target RelativeTarget.target_mark)) q
  change project (E.symm (C q))=C q
  rw [← hC,E.symm_apply_apply]
  simp [RelativePivotHull.project]

theorem hullJet_C (q : Rat) :
    hullJet (C q)=Brent.Jets.constant Rat q := by
  rw [← solution_C q,hullJet_solution]
  exact weightedJet_C _ q

theorem hullJet_parameter_snd : (hullJet parameter).snd=1 := by
  rw [RelativeParameter.parameter,map_mul,hullJet_C,hullJet_solution]
  change normalScale⁻¹*(ambientJet h).snd+0*(ambientJet h).fst=1
  rw [receiver_snd,zero_mul,add_zero,inv_mul_cancel₀ RelativeParameter.normalScale_nonzero]

/-- All eighty-four divided errors vanish at the rational mark.
This is a consequence of the actual full normal and exact
divisibility; the all-orders vanishing is a separate rank-84 step. -/
theorem divided_mark_zero (e : Fin 84 → Hull)
    (he : ∀ i, RelativeDivisor.residual i=parameter*e i) :
    ∀ i, constantCoeff (e i)=0 := by
  intro i
  have hr : hullJet (RelativeDivisor.residual i)=0 := by
    change hullJet (RelativeTarget.solution
      (total (ActualAnchor.omitted i)-RelativeTarget.target (ActualAnchor.omitted i)))=0
    rw [hullJet_solution,residual_jet_zero]
  rw [he i,map_mul] at hr
  have hs := congrArg (fun x : DualNumber Rat => x.snd) hr
  rw [DualNumber.snd_mul,hullJet_parameter_snd,hullJet_fst parameter,
    RelativeParameter.parameter_mark,hullJet_fst (e i)] at hs
  simpa using hs

end Brent.Paper2.Residual.RelativeNormal
