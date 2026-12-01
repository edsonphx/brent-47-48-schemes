import Brent.Paper2.Geometry.AbsoluteParameterDominance
import Brent.Paper2.Geometry.LocalSpectralRecovery
import Brent.Paper2.Nonlinear.CubicIrreducibilityWitness
import Brent.Paper2.Nonlinear.ActualCubic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Actual generic receiving pencil on the local polynomial ring at
the rational arithmetic witness. The physical regularity proof is
the same sequence of exact rational operations used at the relative
formal source, but the coefficient field here is the rational
function field in the eight independent absolute parameters. -/
namespace Brent.Paper2.Geometry.GenericCubicLocal
open scoped BigOperators
open Nonlinear RegularAt
open Residual.RelativeReceivingRoot (offset slope cubicPolynomial map_cubicPolynomial cubicPolynomial_eval)
open AbsoluteParameterDominance (Index P F genericBase genericU genericA)
open Receiving (GraphBase)
open PhysicalSource (M8)
noncomputable section
local instance : DecidableEq F := Classical.decEq F

def witness : Index → Rat
  | .inl i => (![3,5,6,3,-6,-5/2] : Fin 6 → Rat) i
  | .inr j => if j=0 then 0 else 1

noncomputable def rho : P →ₐ[Rat] Rat := MvPolynomial.aeval witness
abbrev Loc := Localization.AtPrime (AffinePrimeImage.mark rho)
abbrev K := F

theorem denominator_le : (AffinePrimeImage.mark rho).primeCompl ≤ nonZeroDivisors P := by
  intro x hx
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  exact hx (by simp [h])

noncomputable def emb : Loc →+* F :=
  IsLocalization.map F (T := nonZeroDivisors P) (RingHom.id P) denominator_le

noncomputable local instance : Algebra Loc F := emb.toAlgebra

local instance : IsScalarTower P Loc F :=
  IsScalarTower.of_algebraMap_eq'
    (by rw [RingHom.algebraMap_toAlgebra,IsLocalization.map_comp,RingHomCompTriple.comp_eq])

local instance : IsFractionRing Loc F :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    (AffinePrimeImage.mark rho).primeCompl Loc F

noncomputable def ctx : Context Loc F :=
  ⟨emb,LocalSpectralRecovery.residue rho,IsFractionRing.injective Loc F,
    fun x h => LocalSpectralRecovery.unit_of_residue rho x
      (isUnit_iff_ne_zero.mpr h)⟩

theorem var_regular (i : Index) :
    At ctx (algebraMap P F (MvPolynomial.X i)) (witness i) := by
  refine ⟨algebraMap P Loc (MvPolynomial.X i),?_,?_⟩
  · change algebraMap Loc F (algebraMap P Loc (MvPolynomial.X i))=_
    exact IsScalarTower.algebraMap_apply P Loc F _
  · rw [show ctx.mark=LocalSpectralRecovery.residue rho from rfl,
      LocalSpectralRecovery.residue_base]
    simp [rho]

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

theorem A_regular : At ctx genericBase.A Receiving.anchorBase.A := var_regular (.inl 0)
theorem T_regular : At ctx genericBase.T Receiving.anchorBase.T := var_regular (.inl 1)
theorem s_regular : At ctx genericBase.s Receiving.anchorBase.s := var_regular (.inl 2)
theorem r_regular : At ctx genericBase.r Receiving.anchorBase.r := var_regular (.inl 3)
theorem z_regular : At ctx genericBase.z Receiving.anchorBase.z := var_regular (.inl 4)
theorem y_regular : At ctx genericBase.y Receiving.anchorBase.y := var_regular (.inl 5)

theorem w_regular : At ctx genericBase.physical.w Receiving.anchorBase.physical.w := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  change At ctx (4*genericBase.A*genericBase.T*genericBase.y/(genericBase.A+genericBase.T)^2-genericBase.z)
    (4*Receiving.anchorBase.A*Receiving.anchorBase.T*Receiving.anchorBase.y/
      (Receiving.anchorBase.A+Receiving.anchorBase.T)^2-Receiving.anchorBase.z)
  regular_scalar

theorem c_regular : At ctx genericBase.c Receiving.anchorBase.c := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hy := y_regular
  unfold Receiving.GraphBase.c ActualGraph.cgraph ActualGraph.g0
    ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar

theorem physical_regular (g : Fin 2) (h i j : Fin 4) :
    let b := if g=0 then genericBase.physical else PhysicalSource.flip genericBase.physical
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
    MatAt ctx (PhysicalSource.D genericBase.physical h)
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
    MatAt ctx (OriginalTotal.shiftFromPhysical genericBase.physical h)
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
    MatAt ctx (MarkedGraph.rawP genericBase.A genericBase.T genericBase.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c) := by
  have hA := A_regular
  have hT := T_regular
  have hc := c_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular :
    MatAt ctx (MarkedGraph.rawQ genericBase.A genericBase.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular
  have hT := T_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular :
    MatAt ctx (MarkedGraph.had genericBase.A genericBase.T)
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
theorem gauge_regular : GaugeAt (Receiving.gauge genericBase)
    (Receiving.gauge Receiving.anchorBase) := by
  let b₀ := Receiving.anchorBase
  let Q := MarkedGraph.rawQ genericBase.A genericBase.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (genericBase.z • MarkedGraph.rawP genericBase.A genericBase.T genericBase.c+genericBase.y • Q)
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
  let den := 4*d*(genericBase.z+1)^2-h*h*genericBase.z*(genericBase.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular
  have hden : At ctx den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(genericBase.z+1)*(genericBase.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*genericBase.z*(genericBase.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : At ctx av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : At ctx bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt ctx
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache ctx (matrix_add ctx (matrix_smul ctx (RegularAt.add ctx (one ctx) ha)
      (matrix_one ctx)) (matrix_smul ctx hb hB))
  let Had := MarkedGraph.had genericBase.A genericBase.T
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
  let lv := 1+2*av+genericBase.z*h*bv/(genericBase.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : At ctx lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : At ctx (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : At ctx ((genericBase.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((genericBase.z+1)*bv) • Bo)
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
  have hJ : MatAt ctx (!![0,-genericBase.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := A_regular
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem shifted_regular (h : Fin 4) :
    MatAt ctx (Receiving.shiftInPhysical genericBase (Receiving.gauge genericBase) h)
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


/-- The reflected graph correction in the receiving block is a
regular scalar, with the sign and index permutation kept exact. -/
theorem eprime_regular (g : Fin 2) (h j : Fin 4) :
    let b := if g=0 then genericBase.physical else PhysicalSource.flip genericBase.physical
    let b₀ := if g=0 then Receiving.anchorBase.physical else
      PhysicalSource.flip Receiving.anchorBase.physical
    At ctx (PhysicalSource.Eprime b h j) (PhysicalSource.Eprime b₀ h j) := by
  have hA := A_regular
  have hT := T_regular
  have hz := z_regular
  have hw := w_regular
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
    MatAt ctx (PhysicalSource.R genericBase.physical h)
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
    At ctx (PhysicalSource.cg genericBase.physical)
      (PhysicalSource.cg Receiving.anchorBase.physical) := by
  have hA : At ctx genericBase.physical.A Receiving.anchorBase.physical.A := A_regular
  have hT : At ctx genericBase.physical.T Receiving.anchorBase.physical.T := T_regular
  have hz : At ctx genericBase.physical.z Receiving.anchorBase.physical.z := z_regular
  have hw := w_regular
  unfold PhysicalSource.cg
  regular_scalar

/-- The even ruling matrix tg is the remaining gauge component
not needed by the common total. Its actual formula is regular. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem tg_regular :
    MatAt ctx (Receiving.gauge genericBase).tg
      (Receiving.gauge Receiving.anchorBase).tg := by
  let g := Receiving.gauge genericBase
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
  let fa := genericBase.z*((1+ea)*ll+2*(g.av+e))+2*(ll+e)+2*g.av*(2+ea)
  let fa₀ := Receiving.anchorBase.z*((1+ea₀)*ll₀+2*(g₀.av+e₀))+
    2*(ll₀+e₀)+2*g₀.av*(2+ea₀)
  let fb := genericBase.z*(eb*ll+g.h*(g.av+e))+2*g.av*(g.h+eb)
  let fb₀ := Receiving.anchorBase.z*(eb₀*ll₀+g₀.h*(g₀.av+e₀))+
    2*g₀.av*(g₀.h+eb₀)
  have hz := z_regular
  have hfa : At ctx fa fa₀ := by dsimp only [fa,fa₀]; regular_scalar
  have hfb : At ctx fb fb₀ := by dsimp only [fb,fb₀]; regular_scalar
  have hi := matrix_inv ctx (matrix_mul ctx hV hJ) (by decide)
  change MatAt ctx
    (Receiving.cache (Receiving.inv (g.V*g.J)*(fb • (1 : M2 K)-fa • g.B)))
    (Receiving.cache (Receiving.inv (g₀.V*g₀.J)*(fb₀ • (1 : M2 Rat)-fa₀ • g₀.B)))
  exact cache ctx (matrix_mul ctx hi
    (matrix_sub ctx (matrix_smul ctx hfb (matrix_one ctx)) (matrix_smul ctx hfa hB)))


local notation "b₀" => Receiving.anchorBase
local notation "b" => genericBase
local notation "g" => Receiving.gauge b
local notation "g₀" => Receiving.gauge b₀

theorem X_regular : MatAt ctx (Receiving.X b) (Receiving.X b₀) :=
  cache ctx (matrix_mul ctx (donor_regular 0)
    (matrix_inv ctx (donor_regular 1) (by decide)))

theorem Q_regular : MatAt ctx (Receiving.Q b) (Receiving.Q b₀) :=
  cache ctx (matrix_sub ctx
    (matrix_sub ctx (matrix_mul ctx X_regular X_regular)
      (matrix_smul ctx cg_regular X_regular))
    (matrix_smul ctx A_regular (matrix_one ctx)))

theorem neg_matrix_regular {I J : Type*} {A : Matrix I J K} {A₀ : Matrix I J Rat}
    (h : MatAt ctx A A₀) : MatAt ctx (-A) (-A₀) :=
  fun i j => RegularAt.neg ctx (h i j)

theorem powers_regular (n : Nat) :
    At ctx (Receiving.powers b.A (PhysicalSource.cg b.physical) n).1
      (Receiving.powers b₀.A (PhysicalSource.cg b₀.physical) n).1 ∧
    At ctx (Receiving.powers b.A (PhysicalSource.cg b.physical) n).2
      (Receiving.powers b₀.A (PhysicalSource.cg b₀.physical) n).2 := by
  induction n with
  | zero => exact ⟨RegularAt.one ctx,RegularAt.zero ctx⟩
  | succ n ih =>
    exact ⟨RegularAt.mul ctx A_regular ih.2,
      RegularAt.sub ctx ih.1 (RegularAt.mul ctx cg_regular ih.2)⟩

theorem coefficient_regular {A : Matrix (Fin 4) (Fin 4) K}
    {A₀ : Matrix (Fin 4) (Fin 4) Rat} (h : MatAt ctx A A₀) (i : Fin 5) :
    At ctx (SmallDet.coeff A i.val) (SmallDet.coeff A₀ i.val) := by
  obtain ⟨L,he,hm⟩ := matrix_lift ctx h
  refine ⟨SmallDet.coeff L i.val,?_,?_⟩
  · simp only [SmallDet.coeff_eq]
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,he]
  · simp only [SmallDet.coeff_eq]
    rw [← Polynomial.coeff_map,← Matrix.charpoly_map,hm]

theorem remainder_regular (j : Fin 2) :
    At ctx (Receiving.quarticRemainder b j)
      (Receiving.quarticRemainder b₀ j) := by
  have hblock : MatAt ctx (Receiving.block (Receiving.X b) 0)
      (Receiving.block (Receiving.X b₀) 0) := fun i j => X_regular _ _
  unfold Receiving.quarticRemainder
  apply RegularAt.sum
  intro i _
  apply RegularAt.mul ctx (coefficient_regular (neg_matrix_regular hblock) i)
  split
  · exact (powers_regular i.val).1
  · exact (powers_regular i.val).2

def rulingMatrix {F : Type*} [Field F] (b : Receiving.GraphBase F)
    (G : Receiving.Gauge F) : Matrix (Fin 2) (Fin 2) F :=
  let p := G.tg 1 1
  let q := -G.tg 1 0
  !![p,b.A*q;q,p-PhysicalSource.cg b.physical*q]

theorem rulingMatrix_regular :
    MatAt ctx (rulingMatrix b g) (rulingMatrix b₀ g₀) := by
  have hp := tg_regular 1 1
  have hq := RegularAt.neg ctx (tg_regular 1 0)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [rulingMatrix,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const]
  · exact hp
  · exact RegularAt.mul ctx A_regular hq
  · exact hq
  · exact RegularAt.sub ctx hp (RegularAt.mul ctx cg_regular hq)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem rulingMatrix_anchor_nonzero : (rulingMatrix b₀ g₀).det≠0 := by decide

theorem ruling_regular (i : Fin 2) :
    At ctx (Receiving.ruling b g i) (Receiving.ruling b₀ g₀ i) := by
  have hi := matrix_inv ctx rulingMatrix_regular rulingMatrix_anchor_nonzero
  change At ctx ((Receiving.inv (rulingMatrix b g)).mulVec
      (Receiving.quarticRemainder b) i)
    ((Receiving.inv (rulingMatrix b₀ g₀)).mulVec
      (Receiving.quarticRemainder b₀) i)
  unfold Matrix.mulVec dotProduct
  exact RegularAt.sum ctx Finset.univ _ _
    (fun j _ => RegularAt.mul ctx (hi i j) (remainder_regular j))


def genericSource : Receiving.Source F := ⟨genericBase,fun _ => 0⟩
def markedSource : Receiving.Source Rat := ⟨Receiving.anchorBase,fun _ => 0⟩

theorem U_regular : At ctx genericU 0 := var_regular (.inr 0)
theorem a_regular : At ctx genericA 1 := var_regular (.inr 1)

theorem S_regular : MatAt ctx (Receiving.S genericSource ⟨genericU,genericA,0⟩)
    (Receiving.S markedSource ⟨0,1,0⟩) := by
  unfold Receiving.S
  apply cache
  exact matrix_add ctx Q_regular
    (matrix_smul ctx U_regular
      (matrix_sub ctx (matrix_smul ctx (ruling_regular 0) (matrix_one ctx))
        (matrix_smul ctx (ruling_regular 1) X_regular)))

theorem offset_regular : MatAt ctx (offset genericSource genericU genericA)
    (offset markedSource 0 1) := by
  unfold offset
  exact matrix_sub ctx (matrix_mul ctx S_regular (receiver_regular 1))
    (matrix_mul ctx Q_regular (matrix_smul ctx a_regular (donor_regular 1)))

theorem slope_regular : MatAt ctx (slope genericSource) (slope markedSource) :=
  matrix_mul ctx Q_regular (donor_regular 0)

def coeff0 : M8 (K:=Loc) := fun i j => RegularAt.lift ctx (offset_regular i j)
def coeff1 : M8 (K:=Loc) := fun i j => RegularAt.lift ctx (slope_regular i j)

theorem coeff0_emb : coeff0.map ctx.emb=offset genericSource genericU genericA :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem coeff1_emb : coeff1.map ctx.emb=slope genericSource :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem coeff0_mark : coeff0.map ctx.mark=offset markedSource 0 1 :=
  Matrix.ext fun i j => RegularAt.lift_mark ctx _
theorem coeff1_mark : coeff1.map ctx.mark=slope markedSource :=
  Matrix.ext fun i j => RegularAt.lift_mark ctx _

def localPolynomial : Polynomial Loc := cubicPolynomial coeff0 coeff1
def genericPolynomial : Polynomial F :=
  cubicPolynomial (offset genericSource genericU genericA) (slope genericSource)

theorem local_to_generic : localPolynomial.map ctx.emb=genericPolynomial := by
  rw [localPolynomial,map_cubicPolynomial,coeff0_emb,coeff1_emb,genericPolynomial]

theorem local_to_witness : localPolynomial.map ctx.mark=
    cubicPolynomial (offset markedSource 0 1) (slope markedSource) := by
  rw [localPolynomial,map_cubicPolynomial,coeff0_mark,coeff1_mark]

end
end Brent.Paper2.Geometry.GenericCubicLocal
