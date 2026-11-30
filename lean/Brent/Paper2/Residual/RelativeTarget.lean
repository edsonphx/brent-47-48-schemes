import Brent.Paper2.Nonlinear.RegularAt
import Brent.Paper2.Residual.RelativePivotHull

/-! The actual varying common total, over six independent formal
base coordinates. Every scalar and matrix inverse used here is
regular at the rational rank-84 anchor. This is the original
Receiving.total formula, not a Taylor approximation or a fitted
total with the same residue. -/
namespace Brent.Paper2.Residual.RelativeTarget
open scoped BigOperators
open MvPowerSeries
open Nonlinear
open RegularAt
open Receiving (GraphBase)
open Spectral.TransferJacobian
open Archive.AmbientChart.SeriesJets
open RelativeAugmentedChart

abbrev BaseRing := MvPowerSeries (Fin 6) Rat
abbrev K := FractionRing BaseRing

noncomputable def ctx : Context BaseRing K where
  emb := algebraMap BaseRing K
  mark := constantCoeff
  inj := IsFractionRing.injective BaseRing K
  unit := fun x hx => isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)

def baseMark : Fin 6 → Rat := ![3,5,6,3,-6,-5/2]

noncomputable def baseSeries (i : Fin 6) : BaseRing := C (baseMark i)+X i
noncomputable def base : GraphBase K :=
  ⟨ctx.emb (baseSeries 0),ctx.emb (baseSeries 1),
    ctx.emb (baseSeries 2),ctx.emb (baseSeries 3),
    ctx.emb (baseSeries 4),ctx.emb (baseSeries 5)⟩

theorem base_regular (i : Fin 6) : At ctx (ctx.emb (baseSeries i)) (baseMark i) :=
  ⟨baseSeries i,rfl,by simp [ctx,baseSeries]⟩

-- Only closed rational nonzero goals are decided by this tactic.
-- All regularity goals are derived by the ring and unit rules.
local macro "regular_scalar" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RegularAt.zero _
    | exact RegularAt.one _
    | apply RegularAt.nat
    | apply RegularAt.int
    | apply RegularAt.add
    | apply RegularAt.sub
    | apply RegularAt.neg
    | apply RegularAt.mul
    | apply RegularAt.pow
    | apply RegularAt.div
    | apply RegularAt.inv
    | decide))

theorem A_regular : At ctx base.A Receiving.anchorBase.A := base_regular 0
theorem T_regular : At ctx base.T Receiving.anchorBase.T := base_regular 1
theorem s_regular : At ctx base.s Receiving.anchorBase.s := base_regular 2
theorem r_regular : At ctx base.r Receiving.anchorBase.r := base_regular 3
theorem z_regular : At ctx base.z Receiving.anchorBase.z := base_regular 4
theorem y_regular : At ctx base.y Receiving.anchorBase.y := base_regular 5

theorem w_regular :
    At ctx base.physical.w Receiving.anchorBase.physical.w := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  change At ctx (4*base.A*base.T*base.y/(base.A+base.T)^2-base.z)
    (4*Receiving.anchorBase.A*Receiving.anchorBase.T*Receiving.anchorBase.y/
      (Receiving.anchorBase.A+Receiving.anchorBase.T)^2-Receiving.anchorBase.z)
  regular_scalar

theorem c_regular : At ctx base.c Receiving.anchorBase.c := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  unfold GraphBase.c ActualGraph.cgraph ActualGraph.g0 ActualGraph.g1
    ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar

theorem physical_regular (g : Fin 2) (h i j : Fin 4) :
    let b := if g=0 then base.physical else PhysicalSource.flip base.physical
    let b₀ := if g=0 then Receiving.anchorBase.physical else
      PhysicalSource.flip Receiving.anchorBase.physical
    At ctx (PhysicalSource.H b h i j) (PhysicalSource.H b₀ h i j) ∧
    At ctx (PhysicalSource.E b h j) (PhysicalSource.E b₀ h j) := by
  have hA := A_regular
  have hT := T_regular
  have hs := s_regular
  have hr := r_regular
  have hz := z_regular
  have hw := w_regular
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    constructor <;>
    simp only [Fin.zero_eta,if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false,
      PhysicalSource.H,PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
      PhysicalSource.sourceDen,PhysicalSource.k,PhysicalSource.flip,
      PhysicalSource.flipT,PhysicalSource.oddSign,PhysicalSource.columnSign,
      PhysicalSource.E,PhysicalSource.Eraw,PhysicalSource.G,PhysicalSource.G0,
      PhysicalSource.f,PhysicalSource.W,PhysicalSource.L,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.head_fin_const] <;>
    simp (config := {zeta := true}) only [Fin.reduceFinMk,Fin.val_zero,Fin.val_one,
      Fin.reduceEq,Fin.reduceLT,if_true,if_false] <;>
    regular_scalar

theorem donor_regular (h : Fin 4) :
    MatAt ctx (PhysicalSource.D base.physical h)
      (PhysicalSource.D Receiving.anchorBase.physical h) := by
  intro i j
  unfold PhysicalSource.D PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := physical_regular g h a b
    unfold PhysicalSource.donor PhysicalSource.diag
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp [g,hgrade,a,b,hd] at hh ⊢
    all_goals first
      | exact RegularAt.sub ctx hh.1 hh.2
      | exact RegularAt.sub ctx hh.1 (RegularAt.zero ctx)
  · exact RegularAt.zero ctx

theorem shift_regular (h : Fin 4) :
    MatAt ctx (OriginalTotal.shiftFromPhysical base.physical h)
      (OriginalTotal.shiftFromPhysical Receiving.anchorBase.physical h) := by
  intro i j
  unfold OriginalTotal.shiftFromPhysical PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := (physical_regular g h a b).2
    unfold PhysicalSource.diag
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp [g,hgrade,a,b,hd] at hh ⊢
    all_goals first | exact hh | exact RegularAt.zero ctx
  · exact RegularAt.zero ctx

abbrev M2 := Matrix (Fin 2) (Fin 2)
theorem rawP_regular :
    MatAt ctx (MarkedGraph.rawP base.A base.T base.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c) := by
  have hA := A_regular
  have hT := T_regular
  have hc := c_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular :
    MatAt ctx (MarkedGraph.rawQ base.A base.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular
  have hT := T_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular :
    MatAt ctx (MarkedGraph.had base.A base.T)
      (MarkedGraph.had Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular
  have hT := T_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.had,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

def GaugeAt (g : Receiving.Gauge K) (g₀ : Receiving.Gauge Rat) : Prop :=
  MatAt ctx g.B g₀.B ∧ MatAt ctx g.Bo g₀.Bo ∧
  MatAt ctx g.V g₀.V ∧ MatAt ctx g.Vo g₀.Vo ∧ MatAt ctx g.J g₀.J ∧
  At ctx g.h g₀.h ∧ At ctx g.d g₀.d ∧ At ctx g.av g₀.av ∧
  At ctx g.bv g₀.bv ∧ At ctx g.lv g₀.lv

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem gauge_regular : GaugeAt (Receiving.gauge base)
    (Receiving.gauge Receiving.anchorBase) := by
  let b₀ := Receiving.anchorBase
  let Q := MarkedGraph.rawQ base.A base.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (base.z • MarkedGraph.rawP base.A base.T base.c+base.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt ctx Q Q₀ := rawQ_regular
  have hY : MatAt ctx Y Y₀ :=
    cache ctx (matrix_add ctx (matrix_smul ctx z_regular rawP_regular)
      (matrix_smul ctx y_regular hQ))
  have hYi : MatAt ctx (Receiving.inv Y) (Receiving.inv Y₀) :=
    matrix_inv ctx hY (by decide)
  let B := Receiving.cache (Q*Receiving.inv Y)
  let B₀ := Receiving.cache (Q₀*Receiving.inv Y₀)
  have hB : MatAt ctx B B₀ := cache ctx (matrix_mul ctx hQ hYi)
  have ht : At ctx (Receiving.tr B) (Receiving.tr B₀) := by
    exact RegularAt.add ctx (hB 0 0) (hB 1 1)
  have hd : At ctx (Receiving.det B) (Receiving.det B₀) := by
    exact RegularAt.sub ctx (RegularAt.mul ctx (hB 0 0) (hB 1 1))
      (RegularAt.mul ctx (hB 0 1) (hB 1 0))
  let h := Receiving.tr B
  let h₀ := Receiving.tr B₀
  let d := Receiving.det B
  let d₀ := Receiving.det B₀
  let den := 4*d*(base.z+1)^2-h*h*base.z*(base.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular
  have hden : At ctx den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(base.z+1)*(base.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*base.z*(base.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : At ctx av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : At ctx bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt ctx
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache ctx (matrix_add ctx (matrix_smul ctx (RegularAt.add ctx (one ctx) ha)
      (matrix_one ctx)) (matrix_smul ctx hb hB))
  let Had := MarkedGraph.had base.A base.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt ctx Had Had₀ := had_regular
  let Yo : M2 K := fun i j => Y i j*Had i j
  let Yo₀ : M2 Rat := fun i j => Y₀ i j*Had₀ i j
  let Qo : M2 K := fun i j => Q i j*Had i j
  let Qo₀ : M2 Rat := fun i j => Q₀ i j*Had₀ i j
  have hYo : MatAt ctx Yo Yo₀ := fun i j => RegularAt.mul ctx (hY i j) (hHad i j)
  have hQo : MatAt ctx Qo Qo₀ := fun i j => RegularAt.mul ctx (hQ i j) (hHad i j)
  let Bo := Receiving.cache (Qo*Receiving.inv Yo)
  let Bo₀ := Receiving.cache (Qo₀*Receiving.inv Yo₀)
  have hBo : MatAt ctx Bo Bo₀ := cache ctx (matrix_mul ctx hQo
    (matrix_inv ctx hYo (by decide)))
  let lv := 1+2*av+base.z*h*bv/(base.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : At ctx lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : At ctx (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : At ctx ((base.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((base.z+1)*bv) • Bo)
  let N₀ := Receiving.cache ((1+av₀+h₀*bv₀) • (1 : M2 Rat)-((b₀.z+1)*bv₀) • Bo₀)
  have hN : MatAt ctx N N₀ := cache ctx (matrix_sub ctx
    (matrix_smul ctx hcoef (matrix_one ctx)) (matrix_smul ctx hcoef' hBo))
  have hAdj : MatAt ctx (Receiving.adj N) (Receiving.adj N₀) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Receiving.adj,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals first | exact hN _ _ | exact RegularAt.neg ctx (hN _ _)
  have hVo : MatAt ctx (Receiving.cache (lv⁻¹ • Receiving.adj N))
      (Receiving.cache (lv₀⁻¹ • Receiving.adj N₀)) :=
    cache ctx (matrix_smul ctx (RegularAt.inv ctx hlv (by decide)) hAdj)
  have hJ : MatAt ctx (!![0,-base.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := A_regular
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shifted_regular (h : Fin 4) :
    MatAt ctx (Receiving.shiftInPhysical base (Receiving.gauge base) h)
      (Receiving.shiftInPhysical Receiving.anchorBase (Receiving.gauge Receiving.anchorBase) h) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular
  have hE := shift_regular
  have he := matrix_inv ctx (matrix_mul ctx hV hJ) (by decide)
  have ho := matrix_inv ctx (matrix_mul ctx hVo hJ) (by decide)
  unfold Receiving.shiftInPhysical
  apply cache
  intro i j
  unfold Receiving.mix2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply RegularAt.sum
  intro k _
  apply RegularAt.mul
  · split
    · exact he _ _
    · exact ho _ _
  · exact hE _ i j

noncomputable def source : Receiving.Source K := ⟨base,fun _ => 0⟩
noncomputable def totalField (k : Fin 8) :=
  Receiving.sliceChange (Receiving.total source) k

def totalMark (k : Fin 8) :=
  Receiving.sliceChange (Receiving.total Receiving.anchorSource) k

theorem total_regular (k : Fin 8) :
    MatAt ctx (totalField k) (totalMark k) := by
  have h (j : Fin 8) : MatAt ctx (Receiving.total source j)
      (Receiving.total Receiving.anchorSource j) := by
    unfold Receiving.total
    split
    · exact donor_regular _
    · exact shifted_regular _
  unfold totalField totalMark Receiving.sliceChange
  split
  · exact matrix_add ctx (h 6) (matrix_smul ctx (RegularAt.nat ctx 3) (h 7))
  · exact h _

theorem total_mark_eq (k : Fin 8) :
    totalMark k=RationalAnchor.T 0 k+RationalAnchor.T 1 k := by
  simp only [RationalAnchor.T,Receiving.anchorAggregate,Receiving.cache_eq]
  unfold totalMark Receiving.sliceChange
  split
  · rw [← Receiving.total_identity Receiving.anchorSource Receiving.anchorInput 6,
        ← Receiving.total_identity Receiving.anchorSource Receiving.anchorInput 7]
    rw [smul_add]
    abel
  · exact (Receiving.total_identity Receiving.anchorSource Receiving.anchorInput k).symm

noncomputable def liftTotal (k : Fin 8) (i j : Fin 8) : BaseRing :=
  RegularAt.lift ctx (total_regular k i j)

theorem liftTotal_emb (k i j : Fin 8) :
    ctx.emb (liftTotal k i j)=totalField k i j :=
  RegularAt.lift_emb _ _

theorem liftTotal_mark (k i j : Fin 8) :
    constantCoeff (liftTotal k i j)=totalMark k i j :=
  RegularAt.lift_mark _ _

noncomputable def packed (i : Fin 256) : BaseRing :=
  let k := Fin.ofNat 8 (i.val/32)
  let j := Fin.ofNat 32 i.val
  liftTotal k (row j) (col (RationalAnchor.parity k) j)

noncomputable def baseIn (i : Fin 6) : PS := X (Sum.inl (Sum.inl i))
theorem baseIn_zero (i : Fin 6) : constantCoeff (baseIn i)=0 :=
  constantCoeff_X _

noncomputable def target (i : Fin 256) : PS := subst baseIn (packed i)

theorem target_mark (i : Fin 256) :
    constantCoeff (target i)=RelativePairChart.packedTotal (RingHom.id Rat) 0 i := by
  have h := constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero baseIn_zero)
    baseIn_zero (show constantCoeff (packed i-C (constantCoeff (packed i)))=0 by simp)
  rw [subst_sub (hasSubst_of_constantCoeff_zero baseIn_zero),map_sub,
    subst_C (hasSubst_of_constantCoeff_zero baseIn_zero)] at h
  have hh : constantCoeff (target i)=constantCoeff (packed i) := by
    simpa [target] using sub_eq_zero.mp h
  rw [hh,packed,liftTotal_mark,total_mark_eq]
  simp [RelativePairChart.packedTotal,RelativePairChart.pair_zero]

theorem target_normal (i : Fin 256) (j : Aug) :
    first (Sum.inr j : Vars) (target i)=0 := by
  unfold first target
  rw [Brent.Formal.coeff_single_subst baseIn_zero]
  simp [baseIn,coeff_X,Finsupp.single_left_inj one_ne_zero]

noncomputable def solution := RelativePivotHull.solution target target_mark target_normal

theorem solution_pivots (i : Fin 172) :
    solution (RelativeAugmentedChart.total (ActualAnchor.selected i)-
      target (ActualAnchor.selected i))=0 :=
  RelativePivotHull.solution_pivots target target_mark target_normal i

theorem solution_h :
    solution RelativeAugmentedChart.h=X (Sum.inr (0 : Fin 1)) :=
  RelativePivotHull.solution_h target target_mark target_normal

end Brent.Paper2.Residual.RelativeTarget
