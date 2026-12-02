import Brent.Paper2.Residual.RelativeAggregateRegular
import Brent.Paper2.Residual.RelativeTransport

/-! Actual frame at a regular graph point. The proof of gauge
regularity is generalized from the moving point so it applies
simultaneously to both graph points in the same fraction field. -/
namespace Brent.Paper2.Residual.RelativeFrameAt
open scoped BigOperators
open Nonlinear RegularAt RelativeFrame RelativeTransport
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource (Marked referenceBase movingBase reference_marked moving_marked)
open RelativeReceivingRoot (actualSource actualInput)
noncomputable section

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

abbrev M2 := Matrix (Fin 2) (Fin 2)
theorem rawP_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (MarkedGraph.rawP p.A p.T p.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c) := by
  have hA := hp.A
  have hT := hp.T
  have hc := RelativeGraphSource.c_regular p hp
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (MarkedGraph.rawQ p.A p.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := hp.A
  have hT := hp.T
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (MarkedGraph.had p.A p.T)
      (MarkedGraph.had Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := hp.A
  have hT := hp.T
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
theorem gauge_regular (p : Receiving.GraphBase K) (hp : Marked p) : GaugeAt (Receiving.gauge p)
    (Receiving.gauge Receiving.anchorBase) := by
  let b₀ := Receiving.anchorBase
  let Q := MarkedGraph.rawQ p.A p.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (p.z • MarkedGraph.rawP p.A p.T p.c+p.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt ctx Q Q₀ := rawQ_regular p hp
  have hY : MatAt ctx Y Y₀ :=
    cache ctx (matrix_add ctx (matrix_smul ctx hp.z (rawP_regular p hp))
      (matrix_smul ctx hp.y hQ))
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
  let den := 4*d*(p.z+1)^2-h*h*p.z*(p.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := hp.z
  have hden : At ctx den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(p.z+1)*(p.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*p.z*(p.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : At ctx av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : At ctx bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt ctx
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache ctx (matrix_add ctx (matrix_smul ctx (RegularAt.add ctx (one ctx) ha)
      (matrix_one ctx)) (matrix_smul ctx hb hB))
  let Had := MarkedGraph.had p.A p.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt ctx Had Had₀ := had_regular p hp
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
  let lv := 1+2*av+p.z*h*bv/(p.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : At ctx lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : At ctx (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : At ctx ((p.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((p.z+1)*bv) • Bo)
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
  have hJ : MatAt ctx (!![0,-p.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := hp.A
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩


theorem graphEven_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (OriginalTotal.graphEven p.A p.T p.c p.z p.y)
      (OriginalTotal.graphEven Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.c Receiving.anchorBase.z Receiving.anchorBase.y) :=
  matrix_add ctx (matrix_smul ctx hp.z (rawP_regular p hp))
    (matrix_smul ctx hp.y (rawQ_regular p hp))

theorem graphOdd_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (OriginalTotal.graphOdd p.A p.T p.c p.z p.y)
      (OriginalTotal.graphOdd Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.c Receiving.anchorBase.z Receiving.anchorBase.y) := by
  intro i j
  unfold OriginalTotal.graphOdd
  exact RegularAt.div ctx
    (RegularAt.mul ctx (graphEven_regular p hp i j) (had_regular p hp i j))
    (RegularAt.add ctx hp.z (RegularAt.one ctx)) (by decide)

theorem graphMatrix_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (graphMatrix p) (graphMatrix Receiving.anchorBase) := by
  intro i j
  unfold graphMatrix OriginalTotal.graph
  split
  · split
    · exact graphEven_regular p hp _ _
    · exact graphOdd_regular p hp _ _
  · exact RegularAt.zero ctx

theorem blockdiag_regular {A B : M2 K} {A₀ B₀ : M2 Rat}
    (hA : MatAt ctx A A₀) (hB : MatAt ctx B B₀) :
    MatAt ctx (Receiving.blockdiag A B) (Receiving.blockdiag A₀ B₀) := by
  intro i j
  unfold Receiving.blockdiag
  split
  · split
    · exact hA _ _
    · exact hB _ _
  · exact RegularAt.zero ctx

theorem lowerFrame_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (lowerFrame p) (lowerFrame Receiving.anchorBase) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular p hp
  exact blockdiag_regular
    (matrix_inv ctx (matrix_mul ctx hV hJ) (by decide))
    (matrix_inv ctx (matrix_mul ctx hVo hJ) (by decide))

theorem lowerGraph_regular (p : Receiving.GraphBase K) (hp : Marked p) :
    MatAt ctx (lowerGraph p) (lowerGraph Receiving.anchorBase) :=
  matrix_mul ctx (lowerFrame_regular p hp) (graphMatrix_regular p hp)

def movingUnit : (RelativeFrame.M (K:=K))ˣ :=
  (lowerGraph_unit_of_regular ctx movingBase
    (lowerGraph_regular movingBase moving_marked)).unit

theorem movingUnit_val : (movingUnit : RelativeFrame.M (K:=K))=lowerGraph movingBase :=
  (lowerGraph_unit_of_regular ctx movingBase
    (lowerGraph_regular movingBase moving_marked)).unit_spec

def anchorUnit : (RelativeFrame.M (K:=Rat))ˣ :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr lowerGraph_anchor_nonzero.isUnit).unit

theorem anchorUnit_val :
    (anchorUnit : RelativeFrame.M (K:=Rat))=lowerGraph Receiving.anchorBase :=
  ((Matrix.isUnit_iff_isUnit_det _).mpr lowerGraph_anchor_nonzero.isUnit).unit_spec

theorem movingInverse_regular :
    MatAt ctx (↑movingUnit⁻¹ : RelativeFrame.M (K:=K))
      (↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat)) := by
  have he : Receiving.inv (lowerGraph movingBase)=(↑movingUnit⁻¹ : RelativeFrame.M (K:=K)) := by
    apply Receiving.inv_of_left
    rw [← movingUnit_val,Units.inv_mul]
  have hm : Receiving.inv (lowerGraph Receiving.anchorBase)=(↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat)) := by
    apply Receiving.inv_of_left
    rw [← anchorUnit_val,Units.inv_mul]
  rw [← he,← hm]
  exact matrix_inv ctx (lowerGraph_regular movingBase moving_marked)
    lowerGraph_anchor_nonzero

/-- No formal source condition is imposed here: the two explicit
graph points have equal upper parameters and the same modulus. -/
def frame : FrameData referenceBase actualSource.base where
  movingUnit := movingUnit
  moving_eq := movingUnit_val
  upper_eq := upper_independent referenceBase.A referenceBase.T
    referenceBase.s referenceBase.r referenceBase.z referenceBase.y
    movingBase.z movingBase.y
  lower_eq := lower_independent referenceBase movingBase rfl rfl
    RelativeGraphSource.same_modulus
  ref_shift := RelativeGraphSource.reference_shift
  mov_shift := RelativeGraphSource.moving_shift

theorem upperRight_regular :
    MatAt ctx
      (upperRight (graphMatrix referenceBase) (graphMatrix movingBase) movingUnit)
      (0 : RelativeFrame.M (K:=Rat)) := by
  have h := matrix_mul ctx (matrix_sub ctx
    (graphMatrix_regular movingBase moving_marked)
    (graphMatrix_regular referenceBase reference_marked)) movingInverse_regular
  simpa [upperRight] using h

theorem lowerRight_regular :
    MatAt ctx (lowerRight (lowerGraph referenceBase) movingUnit)
      (1 : RelativeFrame.M (K:=Rat)) := by
  have h := matrix_mul ctx (lowerGraph_regular referenceBase reference_marked)
    movingInverse_regular
  simpa [lowerRight,← anchorUnit_val,Units.mul_inv] using h

def actualFlat (g : Fin 2) : RelativeTransport.Full (R:=K) :=
  transported referenceBase actualSource actualInput frame g

def entryIndex (i j : Fin 8) : Fin 64 := ⟨8*i.val+j.val,by
  have := i.isLt
  have := j.isLt
  omega⟩

theorem entryIndex_left (i j : Fin 8) :
    Fin.ofNat 8 ((entryIndex i j).val/8)=i := by
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  simp [entryIndex,Fin.ofNat]
  omega

theorem entryIndex_right (i j : Fin 8) :
    Fin.ofNat 8 (entryIndex i j).val=j := by
  apply Fin.ext
  have := j.isLt
  simp [entryIndex,Fin.ofNat,Nat.add_mod,Nat.mod_eq_of_lt j.isLt]

theorem entryIndex_inverse (j : Fin 64) :
    entryIndex (Fin.ofNat 8 (j.val/8)) (Fin.ofNat 8 j.val)=j := by
  apply Fin.ext
  have := j.isLt
  simp [entryIndex,Fin.ofNat]
  omega

def slices (g : Fin 2) (k : Fin 8) : Matrix (Fin 8) (Fin 8) K :=
  fun i j => actualFlat g k (entryIndex i j)

theorem slices_flat (g : Fin 2) : full (slices g)=actualFlat g := by
  ext i j
  exact congrArg (actualFlat g i) (entryIndex_inverse j)

theorem stack_regular {U V : RelativeTransport.Half (R:=K)}
    {U₀ V₀ : RelativeTransport.Half (R:=Rat)}
    (hU : MatAt ctx U U₀) (hV : MatAt ctx V V₀) :
    MatAt ctx (stack U V) (stack U₀ V₀) := by
  intro i j
  unfold stack
  split
  · exact hU _ _
  · exact hV _ _

theorem actualFlat_regular (g : Fin 2) :
    MatAt ctx (actualFlat g)
      (full (Receiving.sliceChange (Receiving.aggregate Receiving.anchorSource
        Receiving.anchorInput g))) := by
  let t := Receiving.aggregate actualSource actualInput g
  let t₀ := Receiving.aggregate Receiving.anchorSource Receiving.anchorInput g
  have ht : MatAt ctx (upper t) (upper t₀) :=
    fun i j => RelativeAggregateRegular.aggregate_regular g (lo i) _ _
  have hb : MatAt ctx (lower t) (lower t₀) :=
    fun i j => RelativeAggregateRegular.aggregate_regular g (hi i) _ _
  have htop : MatAt ctx
      (top (graphMatrix referenceBase) (graphMatrix movingBase) movingUnit
        (upper t) (lower t)) (upper t₀) := by
    unfold top
    simpa only [zero_mul,add_zero] using
      (matrix_add ctx ht (matrix_mul ctx upperRight_regular hb))
  have hbottom : MatAt ctx
      (bottom (lowerGraph referenceBase) movingUnit (lower t)) (lower t₀) := by
    unfold bottom
    simpa only [one_mul] using (matrix_mul ctx lowerRight_regular hb)
  have hstack := stack_regular htop hbottom
  rw [stack_halves] at hstack
  have hm : MatAt ctx (sliceMatrix (R:=K)) (sliceMatrix (R:=Rat)) := by
    intro i j
    unfold sliceMatrix
    split <;> split <;> regular_scalar
  rw [← slice_change]
  exact matrix_mul ctx hm hstack

/-- All 1024 transported entries have exact regular lifts and
the rational anchor of the polynomial chart. -/
theorem slices_regular (g : Fin 2) (k : Fin 8) :
    MatAt ctx (slices g k) (RationalAnchor.T g k) := by
  intro i j
  have h := actualFlat_regular g k (entryIndex i j)
  simpa only [slices,full,entryIndex_left,entryIndex_right,
    RationalAnchor.T,Receiving.anchorAggregate,Receiving.cache_eq] using h

theorem actual_minor_zero :
    Geometry.ActualReceiverMinor.minor (full (slices 0))=0 := by
  rw [slices_flat]
  exact transported_minor referenceBase actualSource actualInput frame

end
end Brent.Paper2.Residual.RelativeFrameAt
