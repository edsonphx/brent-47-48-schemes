import Brent.Paper2.Nonlinear.Agent27RankSource
import Brent.Paper2.Nonlinear.ActualRulingRatio

/-! Lift the actual source formulas (not the archived coefficient
matrix) through the integer-polynomial local rings. The closed
residue coordinate is the original graph input in characteristic 1021.
The proofs follow the factorized physical definitions, including
the reflected receiving correction and the actual gauge. -/
namespace Brent.Paper2.Nonlinear.Agent27RankPhysical
open scoped BigOperators
open Agent27RankSource ModularRegularAt
open Receiving
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
local instance : DecidableEq K := Classical.decEq K
variable (o : Fin 2)
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

local macro "regular_scalar" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact ModularRegularAt.zero _
    | exact ModularRegularAt.one _
    | apply ModularRegularAt.nat
    | apply ModularRegularAt.int
    | apply ModularRegularAt.add
    | apply ModularRegularAt.sub
    | apply ModularRegularAt.neg
    | apply ModularRegularAt.mul
    | apply ModularRegularAt.pow
    | apply ModularRegularAt.div
    | apply ModularRegularAt.inv
    | decide))

theorem A_regular : At (ctx o) base.A anchor.A := (base_regular o).A
theorem T_regular : At (ctx o) base.T anchor.T := (base_regular o).T
theorem s_regular : At (ctx o) base.s anchor.s := (base_regular o).s
theorem r_regular : At (ctx o) base.r anchor.r := (base_regular o).r
theorem z_regular : At (ctx o) base.z anchor.z := (base_regular o).z
theorem y_regular : At (ctx o) base.y anchor.y := (base_regular o).y

theorem w_regular : At (ctx o) base.physical.w anchor.physical.w := by
  have hA := A_regular o
  have hT := T_regular o
  have hz := z_regular o
  have hy := y_regular o
  change At (ctx o) (4*base.A*base.T*base.y/(base.A+base.T)^2-base.z)
    (4*anchor.A*anchor.T*anchor.y/(anchor.A+anchor.T)^2-anchor.z)
  regular_scalar

theorem c_regular : At (ctx o) base.c anchor.c := by
  have hA := A_regular o
  have hT := T_regular o
  have hz := z_regular o
  have hy := y_regular o
  unfold GraphBase.c ActualGraph.cgraph ActualGraph.g1 ActualGraph.g0
    ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar

theorem physical_regular (g : Fin 2) (h i j : Fin 4) :
    let b := if g=0 then base.physical else PhysicalSource.flip base.physical
    let b₀ := if g=0 then anchor.physical else
      PhysicalSource.flip anchor.physical
    At (ctx o) (PhysicalSource.H b h i j) (PhysicalSource.H b₀ h i j) ∧
    At (ctx o) (PhysicalSource.E b h j) (PhysicalSource.E b₀ h j) := by
  have hA := A_regular o
  have hT := T_regular o
  have hs := s_regular o
  have hr := r_regular o
  have hz := z_regular o
  have hw := w_regular o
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
    MatAt (ctx o) (PhysicalSource.D base.physical h)
      (PhysicalSource.D anchor.physical h) := by
  intro i j
  unfold PhysicalSource.D PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := physical_regular o g h a b
    unfold PhysicalSource.donor PhysicalSource.diag
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp [g,hgrade,a,b,hd] at hh ⊢
    all_goals first
      | exact ModularRegularAt.sub (ctx o) hh.1 hh.2
      | exact ModularRegularAt.sub (ctx o) hh.1 (ModularRegularAt.zero (ctx o))
  · exact ModularRegularAt.zero (ctx o)

abbrev M2 := Matrix (Fin 2) (Fin 2)
theorem rawP_regular :
    MatAt (ctx o) (MarkedGraph.rawP base.A base.T base.c)
      (MarkedGraph.rawP anchor.A anchor.T anchor.c) := by
  have hA := A_regular o
  have hT := T_regular o
  have hc := c_regular o
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular :
    MatAt (ctx o) (MarkedGraph.rawQ base.A base.T)
      (MarkedGraph.rawQ anchor.A anchor.T) := by
  have hA := A_regular o
  have hT := T_regular o
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular :
    MatAt (ctx o) (MarkedGraph.had base.A base.T)
      (MarkedGraph.had anchor.A anchor.T) := by
  have hA := A_regular o
  have hT := T_regular o
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.had,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

def GaugeAt (g : Receiving.Gauge K) (g₀ : Receiving.Gauge E) : Prop :=
  MatAt (ctx o) g.B g₀.B ∧ MatAt (ctx o) g.Bo g₀.Bo ∧
  MatAt (ctx o) g.V g₀.V ∧ MatAt (ctx o) g.Vo g₀.Vo ∧ MatAt (ctx o) g.J g₀.J ∧
  At (ctx o) g.h g₀.h ∧ At (ctx o) g.d g₀.d ∧ At (ctx o) g.av g₀.av ∧
  At (ctx o) g.bv g₀.bv ∧ At (ctx o) g.lv g₀.lv

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem gauge_regular : GaugeAt o (Receiving.gauge base)
    (Receiving.gauge anchor) := by
  let b₀ := anchor
  let Q := MarkedGraph.rawQ base.A base.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (base.z • MarkedGraph.rawP base.A base.T base.c+base.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt (ctx o) Q Q₀ := rawQ_regular o
  have hY : MatAt (ctx o) Y Y₀ :=
    cache (ctx o) (matrix_add (ctx o) (matrix_smul (ctx o) (z_regular o) (rawP_regular o))
      (matrix_smul (ctx o) (y_regular o) hQ))
  have hYi : MatAt (ctx o) (Receiving.inv Y) (Receiving.inv Y₀) :=
    matrix_inv (ctx o) hY (by decide)
  let B := Receiving.cache (Q*Receiving.inv Y)
  let B₀ := Receiving.cache (Q₀*Receiving.inv Y₀)
  have hB : MatAt (ctx o) B B₀ := cache (ctx o) (matrix_mul (ctx o) hQ hYi)
  have ht : At (ctx o) (Receiving.tr B) (Receiving.tr B₀) := by
    exact ModularRegularAt.add (ctx o) (hB 0 0) (hB 1 1)
  have hd : At (ctx o) (Receiving.det B) (Receiving.det B₀) := by
    exact ModularRegularAt.sub (ctx o) (ModularRegularAt.mul (ctx o) (hB 0 0) (hB 1 1))
      (ModularRegularAt.mul (ctx o) (hB 0 1) (hB 1 0))
  let h := Receiving.tr B
  let h₀ := Receiving.tr B₀
  let d := Receiving.det B
  let d₀ := Receiving.det B₀
  let den := 4*d*(base.z+1)^2-h*h*base.z*(base.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular o
  have hden : At (ctx o) den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(base.z+1)*(base.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*base.z*(base.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : At (ctx o) av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : At (ctx o) bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt (ctx o)
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 E)+bv₀ • B₀)) :=
    cache (ctx o) (matrix_add (ctx o) (matrix_smul (ctx o) (ModularRegularAt.add (ctx o) (one (ctx o)) ha)
      (matrix_one (ctx o))) (matrix_smul (ctx o) hb hB))
  let Had := MarkedGraph.had base.A base.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt (ctx o) Had Had₀ := had_regular o
  let Yo : M2 K := fun i j => Y i j*Had i j
  let Yo₀ : M2 E := fun i j => Y₀ i j*Had₀ i j
  let Qo : M2 K := fun i j => Q i j*Had i j
  let Qo₀ : M2 E := fun i j => Q₀ i j*Had₀ i j
  have hYo : MatAt (ctx o) Yo Yo₀ := fun i j => ModularRegularAt.mul (ctx o) (hY i j) (hHad i j)
  have hQo : MatAt (ctx o) Qo Qo₀ := fun i j => ModularRegularAt.mul (ctx o) (hQ i j) (hHad i j)
  let Bo := Receiving.cache (Qo*Receiving.inv Yo)
  let Bo₀ := Receiving.cache (Qo₀*Receiving.inv Yo₀)
  have hBo : MatAt (ctx o) Bo Bo₀ := cache (ctx o) (matrix_mul (ctx o) hQo
    (matrix_inv (ctx o) hYo (by decide)))
  let lv := 1+2*av+base.z*h*bv/(base.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : At (ctx o) lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : At (ctx o) (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : At (ctx o) ((base.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((base.z+1)*bv) • Bo)
  let N₀ := Receiving.cache ((1+av₀+h₀*bv₀) • (1 : M2 E)-((b₀.z+1)*bv₀) • Bo₀)
  have hN : MatAt (ctx o) N N₀ := cache (ctx o) (matrix_sub (ctx o)
    (matrix_smul (ctx o) hcoef (matrix_one (ctx o))) (matrix_smul (ctx o) hcoef' hBo))
  have hAdj : MatAt (ctx o) (Receiving.adj N) (Receiving.adj N₀) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Receiving.adj,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals first | exact hN _ _ | exact ModularRegularAt.neg (ctx o) (hN _ _)
  have hVo : MatAt (ctx o) (Receiving.cache (lv⁻¹ • Receiving.adj N))
      (Receiving.cache (lv₀⁻¹ • Receiving.adj N₀)) :=
    cache (ctx o) (matrix_smul (ctx o) (ModularRegularAt.inv (ctx o) hlv (by decide)) hAdj)
  have hJ : MatAt (ctx o) (!![0,-base.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 E) := by
    intro i j
    have hA := A_regular o
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shifted_regular (h : Fin 4) :
    MatAt (ctx o) (Receiving.shiftInPhysical base (Receiving.gauge base) h)
      (Receiving.shiftInPhysical anchor (Receiving.gauge anchor) h) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular o
  have hE := shift_regular
  have he := matrix_inv (ctx o) (matrix_mul (ctx o) hV hJ) (by decide)
  have ho := matrix_inv (ctx o) (matrix_mul (ctx o) hVo hJ) (by decide)
  unfold Receiving.shiftInPhysical
  apply cache
  intro i j
  unfold Receiving.mix2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply ModularRegularAt.sum
  intro k _
  apply ModularRegularAt.mul
  · split
    · exact he _ _
    · exact ho _ _
  · exact hE _ i j


/-- The reflected graph correction in the receiving block is a
regular scalar, with the sign and index permutation kept exact. -/
theorem eprime_regular (g : Fin 2) (h j : Fin 4) :
    let b := if g=0 then base.physical else PhysicalSource.flip base.physical
    let b₀ := if g=0 then anchor.physical else
      PhysicalSource.flip anchor.physical
    At (ctx o) (PhysicalSource.Eprime b h j) (PhysicalSource.Eprime b₀ h j) := by
  have hA := A_regular o
  have hT := T_regular o
  have hz := z_regular o
  have hw := w_regular o
  fin_cases g <;> fin_cases h <;> fin_cases j <;>
    simp only [Fin.zero_eta,if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false,
      PhysicalSource.Eprime,PhysicalSource.reflectScale,PhysicalSource.pair,
      PhysicalSource.Eraw,PhysicalSource.G,PhysicalSource.G0,PhysicalSource.f,
      PhysicalSource.W,PhysicalSource.L,PhysicalSource.k,PhysicalSource.flip,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.head_fin_const] <;>
    simp (config := {zeta := true}) only [Fin.reduceFinMk,Fin.val_zero,Fin.val_one,
      Fin.reduceEq,Fin.reduceLT,if_true,if_false] <;> regular_scalar

theorem receiver_regular (h : Fin 4) :
    MatAt (ctx o) (PhysicalSource.R base.physical h)
      (PhysicalSource.R anchor.physical h) := by
  intro i j
  unfold PhysicalSource.R PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := (physical_regular o g (PhysicalSource.pair h) a b).1
    have he := eprime_regular o g (PhysicalSource.pair h) b
    have hA := A_regular o
    unfold PhysicalSource.receiver PhysicalSource.diag
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp only [g,hgrade,if_true,if_false,a,b,hd] at hh he ⊢ <;>
      split <;> regular_scalar
  · exact ModularRegularAt.zero (ctx o)

theorem cg_regular :
    At (ctx o) (PhysicalSource.cg base.physical)
      (PhysicalSource.cg anchor.physical) := by
  have hA : At (ctx o) base.physical.A anchor.physical.A := A_regular o
  have hT : At (ctx o) base.physical.T anchor.physical.T := T_regular o
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hw := w_regular o
  unfold PhysicalSource.cg
  regular_scalar

/-- The even ruling matrix tg is the remaining gauge component
not needed by the common total. Its actual formula is regular. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tg_regular :
    MatAt (ctx o) (Receiving.gauge base).tg
      (Receiving.gauge anchor).tg := by
  let g := Receiving.gauge base
  let g₀ := Receiving.gauge anchor
  obtain ⟨hB,_,hV,_,hJ,hh,hd,ha,hb,_⟩ := gauge_regular o
  let e := g.av*g.av+g.h*g.av*g.bv+g.d*g.bv*g.bv
  let e₀ := g₀.av*g₀.av+g₀.h*g₀.av*g₀.bv+g₀.d*g₀.bv*g₀.bv
  let ea := 2*g.av+g.h*g.bv
  let ea₀ := 2*g₀.av+g₀.h*g₀.bv
  let eb := g.h*g.av+2*g.d*g.bv
  let eb₀ := g₀.h*g₀.av+2*g₀.d*g₀.bv
  let ll := 1+2*g.av+g.h*g.bv
  let ll₀ := 1+2*g₀.av+g₀.h*g₀.bv
  have he : At (ctx o) e e₀ := by dsimp only [e,e₀]; regular_scalar
  have hea : At (ctx o) ea ea₀ := by dsimp only [ea,ea₀]; regular_scalar
  have heb : At (ctx o) eb eb₀ := by dsimp only [eb,eb₀]; regular_scalar
  have hll : At (ctx o) ll ll₀ := by dsimp only [ll,ll₀]; regular_scalar
  let fa := base.z*((1+ea)*ll+2*(g.av+e))+2*(ll+e)+2*g.av*(2+ea)
  let fa₀ := anchor.z*((1+ea₀)*ll₀+2*(g₀.av+e₀))+
    2*(ll₀+e₀)+2*g₀.av*(2+ea₀)
  let fb := base.z*(eb*ll+g.h*(g.av+e))+2*g.av*(g.h+eb)
  let fb₀ := anchor.z*(eb₀*ll₀+g₀.h*(g₀.av+e₀))+
    2*g₀.av*(g₀.h+eb₀)
  have hz := z_regular o
  have hfa : At (ctx o) fa fa₀ := by dsimp only [fa,fa₀]; regular_scalar
  have hfb : At (ctx o) fb fb₀ := by dsimp only [fb,fb₀]; regular_scalar
  have hi := matrix_inv (ctx o) (matrix_mul (ctx o) hV hJ) (by decide)
  change MatAt (ctx o)
    (Receiving.cache (Receiving.inv (g.V*g.J)*(fb • (1 : M2 K)-fa • g.B)))
    (Receiving.cache (Receiving.inv (g₀.V*g₀.J)*(fb₀ • (1 : M2 E)-fa₀ • g₀.B)))
  exact cache (ctx o) (matrix_mul (ctx o) hi
    (matrix_sub (ctx o) (matrix_smul (ctx o) hfb (matrix_one (ctx o))) (matrix_smul (ctx o) hfa hB)))

end
end Brent.Paper2.Residual.RelativeMovingRegular

theorem eprime_regular (g : Fin 2) (h j : Fin 4) :
    let b := if g=0 then base.physical else PhysicalSource.flip base.physical
    let b₀ := if g=0 then anchor.physical else
      PhysicalSource.flip anchor.physical
    At (ctx o) (PhysicalSource.Eprime b h j) (PhysicalSource.Eprime b₀ h j) := by
  have hA := A_regular o
  have hT := T_regular o
  have hz := z_regular o
  have hw := w_regular o
  fin_cases g <;> fin_cases h <;> fin_cases j <;>
    simp only [Fin.zero_eta,if_pos rfl,show (1 : Fin 2)≠0 by decide,if_false,
      PhysicalSource.Eprime,PhysicalSource.reflectScale,PhysicalSource.pair,
      PhysicalSource.Eraw,PhysicalSource.G,PhysicalSource.G0,PhysicalSource.f,
      PhysicalSource.W,PhysicalSource.L,PhysicalSource.k,PhysicalSource.flip,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      Matrix.head_fin_const] <;>
    simp (config := {zeta := true}) only [Fin.reduceFinMk,Fin.val_zero,Fin.val_one,
      Fin.reduceEq,Fin.reduceLT,if_true,if_false] <;> regular_scalar

theorem receiver_regular (h : Fin 4) :
    MatAt (ctx o) (PhysicalSource.R base.physical h)
      (PhysicalSource.R anchor.physical h) := by
  intro i j
  unfold PhysicalSource.R PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := (physical_regular o g (PhysicalSource.pair h) a b).1
    have he := eprime_regular o g (PhysicalSource.pair h) b
    have hA := A_regular o
    unfold PhysicalSource.receiver PhysicalSource.diag
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp only [g,hgrade,if_true,if_false,a,b,hd] at hh he ⊢ <;>
      split <;> regular_scalar
  · exact ModularRegularAt.zero (ctx o)

theorem cg_regular :
    At (ctx o) (PhysicalSource.cg base.physical)
      (PhysicalSource.cg anchor.physical) := by
  have hA : At (ctx o) base.physical.A anchor.physical.A := A_regular o
  have hT : At (ctx o) base.physical.T anchor.physical.T := T_regular o
  have hz : At (ctx o) base.physical.z anchor.physical.z := z_regular o
  have hw := w_regular o
  unfold PhysicalSource.cg
  regular_scalar



end
end Brent.Paper2.Nonlinear.Agent27RankPhysical
