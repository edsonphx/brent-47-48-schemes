import Brent.Paper2.Residual.RelativeVerticalFirstRow

/-! Exact vanishing of derivatives of all graph-dependent matrices
in the u and a directions. The proof reuses the same rational
formulas and unit certificates as regularity, but tracks zero
first coefficients as well as marked values. -/
namespace Brent.Paper2.Residual.RelativeFixedGraphJets
open scoped BigOperators
open MvPowerSeries Nonlinear RegularAt
open RelativeJetArithmetic
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource
noncomputable section

def Fixed (j : Fin 3) (x : K) (q : Rat) : Prop :=
  ∃ h : At ctx x q, d j h=0

theorem Fixed.derivative {j : Fin 3} {x : K} {q : Rat}
    (h : Fixed j x q) (h' : At ctx x q) : d j h'=0 := by
  obtain ⟨h,hz⟩ := h
  exact (d_congr j h' h rfl).trans hz

theorem zero (j : Fin 3) : Fixed j 0 0 := ⟨RegularAt.zero ctx,d_zero j⟩
theorem one (j : Fin 3) : Fixed j 1 1 := ⟨RegularAt.one ctx,d_one j⟩
theorem nat (j : Fin 3) (n : Nat) : Fixed j (n : K) (n : Rat) :=
  ⟨RegularAt.nat ctx n,d_nat j n⟩

theorem int (j : Fin 3) (n : Int) : Fixed j (n : K) (n : Rat) := by
  refine ⟨RegularAt.int ctx n,?_⟩
  have he : ctx.emb (C (n : Rat))=(n : K) := by simp [ctx]
  have h := RegularAt.lift_unique ctx (RegularAt.int ctx n) _ he
  simp [d,h,RelativeSourceJets.first,RelativeSourceJets.jet_C]

theorem add {j : Fin 3} {x y : K} {q r : Rat}
    (hx : Fixed j x q) (hy : Fixed j y r) : Fixed j (x+y) (q+r) := by
  obtain ⟨hx,hxd⟩ := hx
  obtain ⟨hy,hyd⟩ := hy
  exact ⟨RegularAt.add ctx hx hy,by rw [d_add,hxd,hyd,add_zero]⟩

theorem neg {j : Fin 3} {x : K} {q : Rat}
    (hx : Fixed j x q) : Fixed j (-x) (-q) := by
  obtain ⟨hx,hxd⟩ := hx
  exact ⟨RegularAt.neg ctx hx,by rw [d_neg,hxd,neg_zero]⟩

theorem sub {j : Fin 3} {x y : K} {q r : Rat}
    (hx : Fixed j x q) (hy : Fixed j y r) : Fixed j (x-y) (q-r) := by
  obtain ⟨hx,hxd⟩ := hx
  obtain ⟨hy,hyd⟩ := hy
  exact ⟨RegularAt.sub ctx hx hy,by rw [d_sub,hxd,hyd,sub_self]⟩

theorem mul {j : Fin 3} {x y : K} {q r : Rat}
    (hx : Fixed j x q) (hy : Fixed j y r) : Fixed j (x*y) (q*r) := by
  obtain ⟨hx,hxd⟩ := hx
  obtain ⟨hy,hyd⟩ := hy
  exact ⟨RegularAt.mul ctx hx hy,by rw [d_mul,hxd,hyd,mul_zero,zero_mul,add_zero]⟩

theorem pow {j : Fin 3} {x : K} {q : Rat}
    (hx : Fixed j x q) (n : Nat) : Fixed j (x^n) (q^n) := by
  induction n with
  | zero => simpa using one j
  | succ n ih => simpa only [pow_succ] using mul ih hx

theorem inv {j : Fin 3} {x : K} {q : Rat}
    (hx : Fixed j x q) (hq : q≠0) : Fixed j x⁻¹ q⁻¹ := by
  obtain ⟨hx,hxd⟩ := hx
  exact ⟨RegularAt.inv ctx hx hq,by rw [d_inv,hxd,neg_zero,zero_div]⟩

theorem div {j : Fin 3} {x y : K} {q r : Rat}
    (hx : Fixed j x q) (hy : Fixed j y r) (hr : r≠0) : Fixed j (x/y) (q/r) := by
  simpa only [div_eq_mul_inv] using mul hx (inv hy hr)

def MatAt (j : Fin 3) {I J : Type*} (A : Matrix I J K)
    (B : Matrix I J Rat) : Prop := ∀ i k, Fixed j (A i k) (B i k)

theorem matrix_derivative {j : Fin 3} {I J : Type*}
    {A : Matrix I J K} {B : Matrix I J Rat}
    (h : MatAt j A B) (ha : RegularAt.MatAt ctx A B) :
    dmat j ha=0 := by
  ext i k
  exact (h i k).derivative (ha i k)

theorem matrix_of_derivative {j : Fin 3} {I J : Type*}
    {A : Matrix I J K} {B : Matrix I J Rat}
    (h : RegularAt.MatAt ctx A B) (hd : dmat j h=0) : MatAt j A B :=
  fun i k => ⟨h i k,congrFun (congrFun hd i) k⟩

theorem matrix_add {j : Fin 3} {I J : Type*}
    {A B : Matrix I J K} {A₀ B₀ : Matrix I J Rat}
    (ha : MatAt j A A₀) (hb : MatAt j B B₀) : MatAt j (A+B) (A₀+B₀) :=
  fun i k => add (ha i k) (hb i k)

theorem matrix_sub {j : Fin 3} {I J : Type*}
    {A B : Matrix I J K} {A₀ B₀ : Matrix I J Rat}
    (ha : MatAt j A A₀) (hb : MatAt j B B₀) : MatAt j (A-B) (A₀-B₀) :=
  fun i k => sub (ha i k) (hb i k)

theorem matrix_smul {j : Fin 3} {I J : Type*}
    {a : K} {a₀ : Rat} {A : Matrix I J K} {A₀ : Matrix I J Rat}
    (ha : Fixed j a a₀) (hA : MatAt j A A₀) : MatAt j (a • A) (a₀ • A₀) :=
  fun i k => mul ha (hA i k)

theorem sum {j : Fin 3} {I : Type*} (s : Finset I) (x : I → K) (q : I → Rat)
    (h : ∀ i ∈ s, Fixed j (x i) (q i)) : Fixed j (∑ i ∈ s,x i) (∑ i ∈ s,q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero j
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self _ _))
      (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem matrix_mul {j : Fin 3} {I J L : Type*} [Fintype J]
    {A : Matrix I J K} {B : Matrix J L K}
    {A₀ : Matrix I J Rat} {B₀ : Matrix J L Rat}
    (ha : MatAt j A A₀) (hb : MatAt j B B₀) : MatAt j (A*B) (A₀*B₀) := by
  intro i k
  simp only [Matrix.mul_apply]
  exact sum Finset.univ _ _ (fun l _ => mul (ha i l) (hb l k))

theorem matrix_inv {j : Fin 3} {n : Nat}
    {A : Matrix (Fin n) (Fin n) K} {A₀ : Matrix (Fin n) (Fin n) Rat}
    (ha : MatAt j A A₀) (hd : A₀.det≠0) :
    MatAt j (Receiving.inv A) (Receiving.inv A₀) := by
  have h : RegularAt.MatAt ctx A A₀ := fun i k => (ha i k).choose
  apply matrix_of_derivative (RegularAt.matrix_inv ctx h hd)
  rw [dmat_inv,matrix_derivative ha h,Matrix.mul_zero,Matrix.zero_mul,neg_zero]

theorem matrix_one (j : Fin 3) {I : Type*} [DecidableEq I] :
    MatAt j (1 : Matrix I I K) (1 : Matrix I I Rat) := by
  intro i k
  by_cases h : i=k
  · simpa [Matrix.one_apply,h] using one j
  · simpa [Matrix.one_apply,h] using zero j

theorem matrix_zero (j : Fin 3) {I J : Type*} :
    MatAt j (0 : Matrix I J K) (0 : Matrix I J Rat) := fun _ _ => zero j

theorem cache {j : Fin 3} {n m : Nat} {A : Matrix (Fin n) (Fin m) K}
    {B : Matrix (Fin n) (Fin m) Rat} (h : MatAt j A B) :
    MatAt j (Receiving.cache A) (Receiving.cache B) := by
  simpa only [Receiving.cache_eq] using h

variable (direction : Fin 3) (hn : direction≠0)
include hn

omit hn in
theorem ref_fixed (i : Fin 6) :
    Fixed direction (ctx.emb (referenceSeries i)) (RelativeTarget.baseMark i) := by
  let h : At ctx (ctx.emb (referenceSeries i)) (RelativeTarget.baseMark i) :=
    ⟨referenceSeries i,rfl,referenceSeries_mark i⟩
  exact ⟨h,by rw [d_of_series direction (referenceSeries i) h]
              exact RelativeSourceJets.baseMap_first direction _⟩

theorem A_regular : Fixed direction movingBase.A Receiving.anchorBase.A := ref_fixed direction 0
theorem T_regular : Fixed direction movingBase.T Receiving.anchorBase.T := ref_fixed direction 1
theorem s_regular : Fixed direction movingBase.s Receiving.anchorBase.s := ref_fixed direction 2
theorem r_regular : Fixed direction movingBase.r Receiving.anchorBase.r := ref_fixed direction 3
theorem z_regular : Fixed direction movingBase.z Receiving.anchorBase.z :=
  ⟨moving_marked.z,by rw [RelativeVerticalFirstRow.movZ_d]; simp [RelativeVerticalFirstRow.zDirection,hn]⟩
theorem y_regular : Fixed direction movingBase.y Receiving.anchorBase.y :=
  ⟨moving_marked.y,by rw [RelativeVerticalFirstRow.movY_d]; simp [RelativeVerticalFirstRow.zDirection,hn]⟩

local macro "regular_scalar" : tactic =>
  `(tactic| (repeat' first
    | assumption
    | exact RelativeFixedGraphJets.zero _
    | exact RelativeFixedGraphJets.one _
    | apply RelativeFixedGraphJets.nat
    | apply RelativeFixedGraphJets.int
    | apply RelativeFixedGraphJets.add
    | apply RelativeFixedGraphJets.sub
    | apply RelativeFixedGraphJets.neg
    | apply RelativeFixedGraphJets.mul
    | apply RelativeFixedGraphJets.pow
    | apply RelativeFixedGraphJets.div
    | apply RelativeFixedGraphJets.inv
    | decide))

theorem w_regular :
    Fixed direction movingBase.physical.w Receiving.anchorBase.physical.w := by
  have hA := A_regular direction hn
  have hT := T_regular direction hn
  have hz := z_regular direction hn
  have hy := y_regular direction hn
  change Fixed direction (4*movingBase.A*movingBase.T*movingBase.y/
      (movingBase.A+movingBase.T)^2-movingBase.z)
    (4*Receiving.anchorBase.A*Receiving.anchorBase.T*Receiving.anchorBase.y/
      (Receiving.anchorBase.A+Receiving.anchorBase.T)^2-Receiving.anchorBase.z)
  regular_scalar

theorem c_regular : Fixed direction movingBase.c Receiving.anchorBase.c := by
  refine ⟨RelativeMovingRegular.c_regular,?_⟩
  rw [d_congr direction _ (show At ctx (ctx.emb commonC) Receiving.anchorBase.c from
    ⟨commonC,rfl,by rw [commonC_mark,Receiving.anchor_c]⟩) moving_common_modulus,
    d_of_series direction commonC]
  exact RelativeSourceJets.baseMap_first direction _

theorem physical_regular (g : Fin 2) (h i j : Fin 4) :
    let b := if g=0 then movingBase.physical else PhysicalSource.flip movingBase.physical
    let b₀ := if g=0 then Receiving.anchorBase.physical else
      PhysicalSource.flip Receiving.anchorBase.physical
    Fixed direction (PhysicalSource.H b h i j) (PhysicalSource.H b₀ h i j) ∧
    Fixed direction (PhysicalSource.E b h j) (PhysicalSource.E b₀ h j) := by
  have hA := A_regular direction hn
  have hT := T_regular direction hn
  have hs := s_regular direction hn
  have hr := r_regular direction hn
  have hz := z_regular direction hn
  have hw := w_regular direction hn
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
    MatAt direction (PhysicalSource.D movingBase.physical h)
      (PhysicalSource.D Receiving.anchorBase.physical h) := by
  intro i j
  unfold PhysicalSource.D PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := physical_regular direction hn g h a b
    unfold PhysicalSource.donor PhysicalSource.diag
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp [g,hgrade,a,b,hd] at hh ⊢
    all_goals first
      | exact sub hh.1 hh.2
      | exact sub hh.1 (zero direction)
  · exact zero direction

theorem shift_regular (h : Fin 4) :
    MatAt direction (OriginalTotal.shiftFromPhysical movingBase.physical h)
      (OriginalTotal.shiftFromPhysical Receiving.anchorBase.physical h) := by
  intro i j
  unfold OriginalTotal.shiftFromPhysical PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := (physical_regular direction hn g h a b).2
    unfold PhysicalSource.diag
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp [g,hgrade,a,b,hd] at hh ⊢
    all_goals first | exact hh | exact zero direction
  · exact zero direction

abbrev M2 := Matrix (Fin 2) (Fin 2)
theorem rawP_regular :
    MatAt direction (MarkedGraph.rawP movingBase.A movingBase.T movingBase.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c) := by
  have hA := A_regular direction hn
  have hT := T_regular direction hn
  have hc := c_regular direction hn
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular :
    MatAt direction (MarkedGraph.rawQ movingBase.A movingBase.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular direction hn
  have hT := T_regular direction hn
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular :
    MatAt direction (MarkedGraph.had movingBase.A movingBase.T)
      (MarkedGraph.had Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular direction hn
  have hT := T_regular direction hn
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.had,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

def GaugeAt (direction : Fin 3) (g : Receiving.Gauge K) (g₀ : Receiving.Gauge Rat) : Prop :=
  MatAt direction g.B g₀.B ∧ MatAt direction g.Bo g₀.Bo ∧
  MatAt direction g.V g₀.V ∧ MatAt direction g.Vo g₀.Vo ∧ MatAt direction g.J g₀.J ∧
  Fixed direction g.h g₀.h ∧ Fixed direction g.d g₀.d ∧ Fixed direction g.av g₀.av ∧
  Fixed direction g.bv g₀.bv ∧ Fixed direction g.lv g₀.lv

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem gauge_regular : GaugeAt direction (Receiving.gauge movingBase)
    (Receiving.gauge Receiving.anchorBase) := by
  let b₀ := Receiving.anchorBase
  let Q := MarkedGraph.rawQ movingBase.A movingBase.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (movingBase.z • MarkedGraph.rawP movingBase.A movingBase.T movingBase.c+movingBase.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt direction Q Q₀ := rawQ_regular direction hn
  have hY : MatAt direction Y Y₀ :=
    cache (matrix_add (matrix_smul (z_regular direction hn) (rawP_regular direction hn))
      (matrix_smul (y_regular direction hn) hQ))
  have hYi : MatAt direction (Receiving.inv Y) (Receiving.inv Y₀) :=
    matrix_inv hY (by decide)
  let B := Receiving.cache (Q*Receiving.inv Y)
  let B₀ := Receiving.cache (Q₀*Receiving.inv Y₀)
  have hB : MatAt direction B B₀ := cache (matrix_mul hQ hYi)
  have ht : Fixed direction (Receiving.tr B) (Receiving.tr B₀) := by
    exact add (hB 0 0) (hB 1 1)
  have hd : Fixed direction (Receiving.det B) (Receiving.det B₀) := by
    exact sub (mul (hB 0 0) (hB 1 1))
      (mul (hB 0 1) (hB 1 0))
  let h := Receiving.tr B
  let h₀ := Receiving.tr B₀
  let d := Receiving.det B
  let d₀ := Receiving.det B₀
  let den := 4*d*(movingBase.z+1)^2-h*h*movingBase.z*(movingBase.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular direction hn
  have hden : Fixed direction den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(movingBase.z+1)*(movingBase.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*movingBase.z*(movingBase.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : Fixed direction av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : Fixed direction bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt direction
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache (matrix_add (matrix_smul (add (one direction) ha)
      (matrix_one direction)) (matrix_smul hb hB))
  let Had := MarkedGraph.had movingBase.A movingBase.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt direction Had Had₀ := had_regular direction hn
  let Yo : M2 K := fun i j => Y i j*Had i j
  let Yo₀ : M2 Rat := fun i j => Y₀ i j*Had₀ i j
  let Qo : M2 K := fun i j => Q i j*Had i j
  let Qo₀ : M2 Rat := fun i j => Q₀ i j*Had₀ i j
  have hYo : MatAt direction Yo Yo₀ := fun i j => mul (hY i j) (hHad i j)
  have hQo : MatAt direction Qo Qo₀ := fun i j => mul (hQ i j) (hHad i j)
  let Bo := Receiving.cache (Qo*Receiving.inv Yo)
  let Bo₀ := Receiving.cache (Qo₀*Receiving.inv Yo₀)
  have hBo : MatAt direction Bo Bo₀ := cache (matrix_mul hQo
    (matrix_inv hYo (by decide)))
  let lv := 1+2*av+movingBase.z*h*bv/(movingBase.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : Fixed direction lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : Fixed direction (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : Fixed direction ((movingBase.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((movingBase.z+1)*bv) • Bo)
  let N₀ := Receiving.cache ((1+av₀+h₀*bv₀) • (1 : M2 Rat)-((b₀.z+1)*bv₀) • Bo₀)
  have hN : MatAt direction N N₀ := cache (matrix_sub
    (matrix_smul hcoef (matrix_one direction)) (matrix_smul hcoef' hBo))
  have hAdj : MatAt direction (Receiving.adj N) (Receiving.adj N₀) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Receiving.adj,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals first | exact hN _ _ | exact neg (hN _ _)
  have hVo : MatAt direction (Receiving.cache (lv⁻¹ • Receiving.adj N))
      (Receiving.cache (lv₀⁻¹ • Receiving.adj N₀)) :=
    cache (matrix_smul (inv hlv (by decide)) hAdj)
  have hJ : MatAt direction (!![0,-movingBase.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := A_regular direction hn
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shifted_regular (h : Fin 4) :
    MatAt direction (Receiving.shiftInPhysical movingBase (Receiving.gauge movingBase) h)
      (Receiving.shiftInPhysical Receiving.anchorBase (Receiving.gauge Receiving.anchorBase) h) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular direction hn
  have hE := shift_regular direction hn
  have he := matrix_inv (matrix_mul hV hJ) (by decide)
  have ho := matrix_inv (matrix_mul hVo hJ) (by decide)
  unfold Receiving.shiftInPhysical
  apply cache
  intro i j
  unfold Receiving.mix2
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum
  intro k _
  apply mul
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
    Fixed direction (PhysicalSource.Eprime b h j) (PhysicalSource.Eprime b₀ h j) := by
  have hA := A_regular direction hn
  have hT := T_regular direction hn
  have hz := z_regular direction hn
  have hw := w_regular direction hn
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
    MatAt direction (PhysicalSource.R movingBase.physical h)
      (PhysicalSource.R Receiving.anchorBase.physical h) := by
  intro i j
  unfold PhysicalSource.R PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := (physical_regular direction hn g (PhysicalSource.pair h) a b).1
    have he := eprime_regular direction hn g (PhysicalSource.pair h) b
    have hA := A_regular direction hn
    unfold PhysicalSource.receiver PhysicalSource.diag
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp only [g,hgrade,if_true,if_false,a,b,hd] at hh he ⊢ <;>
      split <;> regular_scalar
  · exact zero direction

theorem cg_regular :
    Fixed direction (PhysicalSource.cg movingBase.physical)
      (PhysicalSource.cg Receiving.anchorBase.physical) := by
  have hA : Fixed direction movingBase.physical.A Receiving.anchorBase.physical.A := A_regular direction hn
  have hT : Fixed direction movingBase.physical.T Receiving.anchorBase.physical.T := T_regular direction hn
  have hz : Fixed direction movingBase.physical.z Receiving.anchorBase.physical.z := z_regular direction hn
  have hw := w_regular direction hn
  unfold PhysicalSource.cg
  regular_scalar

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
/-- The even ruling matrix tg is the remaining gauge component
not needed by the common total. Its actual formula is regular. -/
theorem tg_regular :
    MatAt direction (Receiving.gauge movingBase).tg
      (Receiving.gauge Receiving.anchorBase).tg := by
  let g := Receiving.gauge movingBase
  let g₀ := Receiving.gauge Receiving.anchorBase
  obtain ⟨hB,_,hV,_,hJ,hh,hd,ha,hb,_⟩ := gauge_regular direction hn
  let e := g.av*g.av+g.h*g.av*g.bv+g.d*g.bv*g.bv
  let e₀ := g₀.av*g₀.av+g₀.h*g₀.av*g₀.bv+g₀.d*g₀.bv*g₀.bv
  let ea := 2*g.av+g.h*g.bv
  let ea₀ := 2*g₀.av+g₀.h*g₀.bv
  let eb := g.h*g.av+2*g.d*g.bv
  let eb₀ := g₀.h*g₀.av+2*g₀.d*g₀.bv
  let ll := 1+2*g.av+g.h*g.bv
  let ll₀ := 1+2*g₀.av+g₀.h*g₀.bv
  have he : Fixed direction e e₀ := by dsimp only [e,e₀]; regular_scalar
  have hea : Fixed direction ea ea₀ := by dsimp only [ea,ea₀]; regular_scalar
  have heb : Fixed direction eb eb₀ := by dsimp only [eb,eb₀]; regular_scalar
  have hll : Fixed direction ll ll₀ := by dsimp only [ll,ll₀]; regular_scalar
  let fa := movingBase.z*((1+ea)*ll+2*(g.av+e))+2*(ll+e)+2*g.av*(2+ea)
  let fa₀ := Receiving.anchorBase.z*((1+ea₀)*ll₀+2*(g₀.av+e₀))+
    2*(ll₀+e₀)+2*g₀.av*(2+ea₀)
  let fb := movingBase.z*(eb*ll+g.h*(g.av+e))+2*g.av*(g.h+eb)
  let fb₀ := Receiving.anchorBase.z*(eb₀*ll₀+g₀.h*(g₀.av+e₀))+
    2*g₀.av*(g₀.h+eb₀)
  have hz := z_regular direction hn
  have hfa : Fixed direction fa fa₀ := by dsimp only [fa,fa₀]; regular_scalar
  have hfb : Fixed direction fb fb₀ := by dsimp only [fb,fb₀]; regular_scalar
  have hi := matrix_inv (matrix_mul hV hJ) (by decide)
  change MatAt direction
    (Receiving.cache (Receiving.inv (g.V*g.J)*(fb • (1 : M2 K)-fa • g.B)))
    (Receiving.cache (Receiving.inv (g₀.V*g₀.J)*(fb₀ • (1 : M2 Rat)-fa₀ • g₀.B)))
  exact cache (matrix_mul hi
    (matrix_sub (matrix_smul hfb (matrix_one direction)) (matrix_smul hfa hB)))

end
end Brent.Paper2.Residual.RelativeFixedGraphJets
