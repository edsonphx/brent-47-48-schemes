import Brent.Paper2.Residual.RelativeGraphSourceCore
import Brent.Paper2.Nonlinear.PhysicalCoefficientRegularity
import Brent.Paper2.Nonlinear.ReceivingGaugeAnchorCertificates

/-! Reuse the actual physical and graph gauge regularity proof of
RelativeTarget at the explicitly lifted moving graph, without
specializing the moving coordinates to their marked values. -/
namespace Brent.Paper2.Residual.RelativeMovingRegular
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (movingBase moving_marked)
open Receiving (GraphBase)
noncomputable section
local instance : DecidableEq K := Classical.decEq K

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
    | (solve | norm_num [Receiving.anchorBase,Receiving.GraphBase.physical,
        OriginalTotal.physicalBase,PhysicalSource.flip])))

theorem A_regular : At ctx movingBase.A Receiving.anchorBase.A := moving_marked.A
theorem T_regular : At ctx movingBase.T Receiving.anchorBase.T := moving_marked.T
theorem s_regular : At ctx movingBase.s Receiving.anchorBase.s := moving_marked.s
theorem r_regular : At ctx movingBase.r Receiving.anchorBase.r := moving_marked.r
theorem z_regular : At ctx movingBase.z Receiving.anchorBase.z := moving_marked.z
theorem y_regular : At ctx movingBase.y Receiving.anchorBase.y := moving_marked.y
theorem w_regular : At ctx movingBase.physical.w Receiving.anchorBase.physical.w :=
  RelativeGraphSource.w_regular movingBase moving_marked
theorem c_regular : At ctx movingBase.c Receiving.anchorBase.c :=
  RelativeGraphSource.c_regular movingBase moving_marked

theorem physical_coordinates_regular :
    PhysicalCoefficientRegularity.BaseAt ctx movingBase.physical
      Receiving.anchorBase.physical :=
  ⟨A_regular,T_regular,s_regular,r_regular,z_regular,w_regular⟩

theorem physical_regular (g : Fin 2) (h i j : Fin 4) :
    let b := if g=0 then movingBase.physical else PhysicalSource.flip movingBase.physical
    let b₀ := if g=0 then Receiving.anchorBase.physical else
      PhysicalSource.flip Receiving.anchorBase.physical
    At ctx (PhysicalSource.H b h i j) (PhysicalSource.H b₀ h i j) ∧
    At ctx (PhysicalSource.E b h j) (PhysicalSource.E b₀ h j) := by
  fin_cases g
  · exact ⟨PhysicalCoefficientRegularity.H_regular physical_coordinates_regular
        Receiving.anchor_physical_units h i j,
      PhysicalCoefficientRegularity.E_regular physical_coordinates_regular
        Receiving.anchor_physical_units h j⟩
  · exact ⟨PhysicalCoefficientRegularity.H_regular physical_coordinates_regular.flip
        Receiving.anchor_physical_units.flip h i j,
      PhysicalCoefficientRegularity.E_regular physical_coordinates_regular.flip
        Receiving.anchor_physical_units.flip h j⟩

theorem donor_regular (h : Fin 4) :
    MatAt ctx (PhysicalSource.D movingBase.physical h)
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
      simp only [g,hgrade,if_true,if_false,a,b,hd,Matrix.sub_apply] at hh ⊢
    all_goals first
      | exact RegularAt.sub ctx hh.1 hh.2
      | exact RegularAt.sub ctx hh.1 (RegularAt.zero ctx)
  · exact RegularAt.zero ctx

theorem shift_regular (h : Fin 4) :
    MatAt ctx (OriginalTotal.shiftFromPhysical movingBase.physical h)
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
      simp only [g,hgrade,if_true,if_false,a,b,hd] at hh ⊢
    all_goals first | exact hh | exact RegularAt.zero ctx
  · exact RegularAt.zero ctx

abbrev M2 := Matrix (Fin 2) (Fin 2)
theorem rawP_regular :
    MatAt ctx (MarkedGraph.rawP movingBase.A movingBase.T movingBase.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c) := by
  have hA := A_regular
  have hT := T_regular
  have hc := c_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular :
    MatAt ctx (MarkedGraph.rawQ movingBase.A movingBase.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular
  have hT := T_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular :
    MatAt ctx (MarkedGraph.had movingBase.A movingBase.T)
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
theorem gauge_regular : GaugeAt (Receiving.gauge movingBase)
    (Receiving.gauge Receiving.anchorBase) := by
  let b₀ := Receiving.anchorBase
  let Q := MarkedGraph.rawQ movingBase.A movingBase.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (movingBase.z • MarkedGraph.rawP movingBase.A movingBase.T movingBase.c+movingBase.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt ctx Q Q₀ := rawQ_regular
  have hY : MatAt ctx Y Y₀ :=
    cache ctx (matrix_add ctx (matrix_smul ctx z_regular rawP_regular)
      (matrix_smul ctx y_regular hQ))
  have hYi : MatAt ctx (Receiving.inv Y) (Receiving.inv Y₀) :=
    matrix_inv ctx hY (by
      simpa only [Y₀,Q₀,b₀,Receiving.cache_eq,Receiving.graphY] using
        Receiving.anchor_graph_nonzero)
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
  let den := 4*d*(movingBase.z+1)^2-h*h*movingBase.z*(movingBase.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular
  have hden : At ctx den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(movingBase.z+1)*(movingBase.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*movingBase.z*(movingBase.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have hden₀ : den₀≠0 := Receiving.anchor_gauge_denominator_nonzero
  have ha : At ctx av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : At ctx bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt ctx
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache ctx (matrix_add ctx (matrix_smul ctx (RegularAt.add ctx (one ctx) ha)
      (matrix_one ctx)) (matrix_smul ctx hb hB))
  let Had := MarkedGraph.had movingBase.A movingBase.T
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
    (matrix_inv ctx hYo (by
      simpa only [Yo₀,Y₀,Had₀,Q₀,b₀,Receiving.cache_eq,Receiving.graphY,
        Matrix.of_apply] using Receiving.anchor_odd_graph_nonzero)))
  let lv := 1+2*av+movingBase.z*h*bv/(movingBase.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hz₀ : b₀.z+1≠0 := by norm_num [b₀,Receiving.anchorBase]
  have hlv : At ctx lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : At ctx (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : At ctx ((movingBase.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((movingBase.z+1)*bv) • Bo)
  let N₀ := Receiving.cache ((1+av₀+h₀*bv₀) • (1 : M2 Rat)-((b₀.z+1)*bv₀) • Bo₀)
  have hN : MatAt ctx N N₀ := cache ctx (matrix_sub ctx
    (matrix_smul ctx hcoef (matrix_one ctx)) (matrix_smul ctx hcoef' hBo))
  have hAdj : MatAt ctx (Receiving.adj N) (Receiving.adj N₀) := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hN 1 1
    · exact RegularAt.neg ctx (hN 0 1)
    · exact RegularAt.neg ctx (hN 1 0)
    · exact hN 0 0
  have hlv₀ : lv₀≠0 := Receiving.anchor_gauge_lv_nonzero
  have hVo : MatAt ctx (Receiving.cache (lv⁻¹ • Receiving.adj N))
      (Receiving.cache (lv₀⁻¹ • Receiving.adj N₀)) :=
    cache ctx (matrix_smul ctx (RegularAt.inv ctx hlv hlv₀) hAdj)
  have hJ : MatAt ctx (!![0,-movingBase.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := A_regular
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shifted_regular (h : Fin 4) :
    MatAt ctx (Receiving.shiftInPhysical movingBase (Receiving.gauge movingBase) h)
      (Receiving.shiftInPhysical Receiving.anchorBase (Receiving.gauge Receiving.anchorBase) h) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular
  have hE := shift_regular
  have he := matrix_inv ctx (matrix_mul ctx hV hJ) Receiving.anchor_even_frame_nonzero
  have ho := matrix_inv ctx (matrix_mul ctx hVo hJ) Receiving.anchor_odd_frame_nonzero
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


/-- The reflected graph correction in the receiving block is a
regular scalar, with the sign and index permutation kept exact. -/
theorem eprime_regular (g : Fin 2) (h j : Fin 4) :
    let b := if g=0 then movingBase.physical else PhysicalSource.flip movingBase.physical
    let b₀ := if g=0 then Receiving.anchorBase.physical else
      PhysicalSource.flip Receiving.anchorBase.physical
    At ctx (PhysicalSource.Eprime b h j) (PhysicalSource.Eprime b₀ h j) := by
  fin_cases g
  · exact PhysicalCoefficientRegularity.Eprime_regular physical_coordinates_regular
      Receiving.anchor_physical_units h j
  · exact PhysicalCoefficientRegularity.Eprime_regular physical_coordinates_regular.flip
      Receiving.anchor_physical_units.flip h j

theorem receiver_regular (h : Fin 4) :
    MatAt ctx (PhysicalSource.R movingBase.physical h)
      (PhysicalSource.R Receiving.anchorBase.physical h) := by
  intro i j
  unfold PhysicalSource.R PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := (physical_regular g (PhysicalSource.pair h) a b).1
    have he := eprime_regular g (PhysicalSource.pair h) b
    have hA := A_regular
    unfold PhysicalSource.receiver PhysicalSource.diag
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp only [g,hgrade,if_true,if_false,a,b,hd] at hh he ⊢ <;>
      split <;> regular_scalar
  · exact RegularAt.zero ctx

theorem cg_regular :
    At ctx (PhysicalSource.cg movingBase.physical)
      (PhysicalSource.cg Receiving.anchorBase.physical) := by
  have hA : At ctx movingBase.physical.A Receiving.anchorBase.physical.A := A_regular
  have hT : At ctx movingBase.physical.T Receiving.anchorBase.physical.T := T_regular
  have hz : At ctx movingBase.physical.z Receiving.anchorBase.physical.z := z_regular
  have hw := w_regular
  unfold PhysicalSource.cg
  regular_scalar

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The even ruling matrix tg is the remaining gauge component
not needed by the common total. Its actual formula is regular. -/
theorem tg_regular :
    MatAt ctx (Receiving.gauge movingBase).tg
      (Receiving.gauge Receiving.anchorBase).tg := by
  let g := Receiving.gauge movingBase
  let g₀ := Receiving.gauge Receiving.anchorBase
  obtain ⟨hB,_,hV,_,hJ,hh,hd,ha,hb,_⟩ := gauge_regular
  let e := g.av*g.av+g.h*g.av*g.bv+g.d*g.bv*g.bv
  let e₀ := g₀.av*g₀.av+g₀.h*g₀.av*g₀.bv+g₀.d*g₀.bv*g₀.bv
  let ea := 2*g.av+g.h*g.bv
  let ea₀ := 2*g₀.av+g₀.h*g₀.bv
  let eb := g.h*g.av+2*g.d*g.bv
  let eb₀ := g₀.h*g₀.av+2*g₀.d*g₀.bv
  let ll := 1+2*g.av+g.h*g.bv
  let ll₀ := 1+2*g₀.av+g₀.h*g₀.bv
  have he : At ctx e e₀ := by dsimp only [e,e₀]; regular_scalar
  have hea : At ctx ea ea₀ := by dsimp only [ea,ea₀]; regular_scalar
  have heb : At ctx eb eb₀ := by dsimp only [eb,eb₀]; regular_scalar
  have hll : At ctx ll ll₀ := by dsimp only [ll,ll₀]; regular_scalar
  let fa := movingBase.z*((1+ea)*ll+2*(g.av+e))+2*(ll+e)+2*g.av*(2+ea)
  let fa₀ := Receiving.anchorBase.z*((1+ea₀)*ll₀+2*(g₀.av+e₀))+
    2*(ll₀+e₀)+2*g₀.av*(2+ea₀)
  let fb := movingBase.z*(eb*ll+g.h*(g.av+e))+2*g.av*(g.h+eb)
  let fb₀ := Receiving.anchorBase.z*(eb₀*ll₀+g₀.h*(g₀.av+e₀))+
    2*g₀.av*(g₀.h+eb₀)
  have hz := z_regular
  have hfa : At ctx fa fa₀ := by dsimp only [fa,fa₀]; regular_scalar
  have hfb : At ctx fb fb₀ := by dsimp only [fb,fb₀]; regular_scalar
  have hi := matrix_inv ctx (matrix_mul ctx hV hJ) Receiving.anchor_even_frame_nonzero
  change MatAt ctx
    (Receiving.cache (Receiving.inv (g.V*g.J)*(fb • (1 : M2 K)-fa • g.B)))
    (Receiving.cache (Receiving.inv (g₀.V*g₀.J)*(fb₀ • (1 : M2 Rat)-fa₀ • g₀.B)))
  exact cache ctx (matrix_mul ctx hi
    (matrix_sub ctx (matrix_smul ctx hfb (matrix_one ctx)) (matrix_smul ctx hfa hB)))

end
end Brent.Paper2.Residual.RelativeMovingRegular
