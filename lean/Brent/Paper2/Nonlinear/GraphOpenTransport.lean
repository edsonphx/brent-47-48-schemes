import Brent.Paper2.Nonlinear.RegularAt
import Brent.Paper2.Nonlinear.GraphReflection

/-! Transport the original graph-open conditions through a regular
local source. A nonzero rational residue certifies only a denominator
or reference unit; every rational formula is lifted through that unit.
The source coefficients and graph/gauge definitions are unchanged. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphOpenTransport
open RegularAt PhysicalSource GraphReflection
variable {R K : Type*} [CommRing R] [Field K] [CharZero K]
noncomputable section
local instance : DecidableEq K := Classical.decEq K
variable (C : RegularAt.Context R K)

structure BaseAt (b : GraphBase K) (b₀ : GraphBase Rat) : Prop where
  A : At C b.A b₀.A
  T : At C b.T b₀.T
  s : At C b.s b₀.s
  r : At C b.r b₀.r
  z : At C b.z b₀.z
  y : At C b.y b₀.y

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
    | apply mul_ne_zero
    | apply pow_ne_zero
    | exact neg_ne_zero.mpr (by assumption)
    | (solve | norm_num)))

theorem nonzero {x : K} {q : Rat} (h : At C x q) (hq : q≠0) : x≠0 := by
  obtain ⟨r,hr,hm⟩ := h
  intro hx
  have hz : r=0 := C.inj (by rw [hr,hx,map_zero])
  exact hq (by rw [← hm,hz,map_zero])

theorem matrix_det {n : Nat}
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin n) Rat}
    (h : MatAt C A B) : At C A.det B.det := by
  obtain ⟨M,he,hm⟩ := RegularAt.matrix_lift C h
  refine ⟨M.det,?_,?_⟩
  · rw [RingHom.map_det,RingHom.mapMatrix_apply,he]
  · rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]

variable {b : GraphBase K} {b₀ : GraphBase Rat}
variable (hb : BaseAt C b b₀) (h₀ : GraphOpen b₀)

theorem graphDen_regular : At C (ActualGraph.g1 b.A b.T b.z b.y)
    (ActualGraph.g1 b₀.A b₀.T b₀.z b₀.y) := by
  have hA := hb.A; have hT := hb.T; have hz := hb.z; have hy := hb.y
  unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar

theorem graphNumerator_regular : At C (ActualGraph.g0 b.A b.T b.z b.y)
    (ActualGraph.g0 b₀.A b₀.T b₀.z b₀.y) := by
  have hA := hb.A; have hT := hb.T; have hz := hb.z; have hy := hb.y
  unfold ActualGraph.g0 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar

theorem c_regular : At C b.c b₀.c :=
  RegularAt.div C (RegularAt.neg C (graphNumerator_regular C hb))
    (graphDen_regular C hb) h₀.g1

theorem w_regular : At C b.physical.w b₀.physical.w := by
  have hA := hb.A; have hT := hb.T; have hz := hb.z; have hy := hb.y
  have hplus := h₀.plus
  change At C (4*b.A*b.T*b.y/(b.A+b.T)^2-b.z)
    (4*b₀.A*b₀.T*b₀.y/(b₀.A+b₀.T)^2-b₀.z)
  regular_scalar

theorem G_regular : At C (PhysicalSource.G b.physical) (PhysicalSource.G b₀.physical) := by
  have hA : At C b.physical.A b₀.physical.A := hb.A
  have hT : At C b.physical.T b₀.physical.T := hb.T
  have hz : At C b.physical.z b₀.physical.z := hb.z
  have hw := w_regular C hb h₀
  unfold PhysicalSource.G PhysicalSource.G0 PhysicalSource.k
  regular_scalar

theorem physical_open : UnitOpen b.physical := by
  have hw := w_regular C hb h₀
  refine ⟨nonzero C hb.A h₀.physical.A,nonzero C hb.T h₀.physical.T,
    nonzero C (RegularAt.add C hb.A (RegularAt.one C)) h₀.physical.A1,
    nonzero C (RegularAt.add C hb.A (RegularAt.pow C hb.T 2)) h₀.physical.k,
    nonzero C (RegularAt.add C hb.s hb.r) h₀.physical.sr,
    nonzero C (RegularAt.add C (RegularAt.mul C hb.s hb.r) (RegularAt.one C)) h₀.physical.sr1,
    nonzero C hb.z h₀.physical.z,
    nonzero C (RegularAt.add C hb.z (RegularAt.one C)) h₀.physical.z1,
    nonzero C (RegularAt.add C hb.z (RegularAt.nat C 2)) h₀.physical.z2,
    nonzero C hw h₀.physical.w,
    nonzero C (RegularAt.add C hw hb.z) h₀.physical.wz,
    nonzero C (G_regular C hb h₀) h₀.physical.G⟩

abbrev M2 := Matrix (Fin 2) (Fin 2)

theorem rawP_regular : MatAt C (MarkedGraph.rawP b.A b.T b.c)
    (MarkedGraph.rawP b₀.A b₀.T b₀.c) := by
  have hA := hb.A; have hT := hb.T; have hc := c_regular C hb h₀
  have hT0 := h₀.physical.T; have hA1 := h₀.physical.A1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular : MatAt C (MarkedGraph.rawQ b.A b.T)
    (MarkedGraph.rawQ b₀.A b₀.T) := by
  have hA := hb.A; have hT := hb.T
  have hplus := h₀.plus; have hA1 := h₀.physical.A1
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular : MatAt C (MarkedGraph.had b.A b.T) (MarkedGraph.had b₀.A b₀.T) := by
  have hA := hb.A; have hT := hb.T
  have hminus := h₀.minus; have hTp := h₀.Tp
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.had,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

def GaugeAt (g : Gauge K) (g₀ : Gauge Rat) : Prop :=
  MatAt C g.B g₀.B ∧ MatAt C g.Bo g₀.Bo ∧
  MatAt C g.V g₀.V ∧ MatAt C g.Vo g₀.Vo ∧ MatAt C g.J g₀.J ∧
  At C g.h g₀.h ∧ At C g.d g₀.d ∧ At C g.av g₀.av ∧
  At C g.bv g₀.bv ∧ At C g.lv g₀.lv

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem gauge_regular : GaugeAt C (gauge b) (gauge b₀) := by
  let p := b
  let hp := hb
  have hz1 := h₀.physical.z1
  let Q := MarkedGraph.rawQ p.A p.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (p.z • MarkedGraph.rawP p.A p.T p.c+p.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt C Q Q₀ := rawQ_regular C hp h₀
  have hY : MatAt C Y Y₀ :=
    cache C (matrix_add C (matrix_smul C hp.z (rawP_regular C hp h₀))
      (matrix_smul C hp.y hQ))
  have hYi : MatAt C (Receiving.inv Y) (Receiving.inv Y₀) :=
    matrix_inv C hY (by simpa only [Receiving.cache_eq] using h₀.evenGraph)
  let B := Receiving.cache (Q*Receiving.inv Y)
  let B₀ := Receiving.cache (Q₀*Receiving.inv Y₀)
  have hB : MatAt C B B₀ := cache C (matrix_mul C hQ hYi)
  have ht : At C (Receiving.tr B) (Receiving.tr B₀) := by
    exact RegularAt.add C (hB 0 0) (hB 1 1)
  have hd : At C (Receiving.det B) (Receiving.det B₀) := by
    exact RegularAt.sub C (RegularAt.mul C (hB 0 0) (hB 1 1))
      (RegularAt.mul C (hB 0 1) (hB 1 0))
  let h := Receiving.tr B
  let h₀ := Receiving.tr B₀
  let d := Receiving.det B
  let d₀ := Receiving.det B₀
  let den := 4*d*(p.z+1)^2-h*h*p.z*(p.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := hp.z
  have hden : At C den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  have hden0 : den₀≠0 := by
    change 4*(gauge b₀).d*(b₀.z+1)^2-(gauge b₀).h*(gauge b₀).h*b₀.z*(b₀.z+2)≠0
    rw [GraphReflection.gauge_reflDen b₀ h₀]
    exact div_ne_zero h₀.refl (pow_ne_zero 2 (GraphReflection.denB_ne b₀.physical h₀.physical h₀.plus))
  let av := -2*d*(p.z+1)*(p.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*p.z*(p.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : At C av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : At C bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt C
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache C (matrix_add C (matrix_smul C (RegularAt.add C (one C) ha)
      (matrix_one C)) (matrix_smul C hb hB))
  let Had := MarkedGraph.had p.A p.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt C Had Had₀ := had_regular C hp h₀
  let Yo : M2 K := fun i j => Y i j*Had i j
  let Yo₀ : M2 Rat := fun i j => Y₀ i j*Had₀ i j
  let Qo : M2 K := fun i j => Q i j*Had i j
  let Qo₀ : M2 Rat := fun i j => Q₀ i j*Had₀ i j
  have hYo : MatAt C Yo Yo₀ := fun i j => RegularAt.mul C (hY i j) (hHad i j)
  have hQo : MatAt C Qo Qo₀ := fun i j => RegularAt.mul C (hQ i j) (hHad i j)
  let Bo := Receiving.cache (Qo*Receiving.inv Yo)
  let Bo₀ := Receiving.cache (Qo₀*Receiving.inv Yo₀)
  have hBo : MatAt C Bo Bo₀ := cache C (matrix_mul C hQo
    (matrix_inv C hYo (by simpa only [Receiving.cache_eq] using h₀.oddGraph)))
  let lv := 1+2*av+p.z*h*bv/(p.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : At C lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : At C (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : At C ((p.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((p.z+1)*bv) • Bo)
  let N₀ := Receiving.cache ((1+av₀+h₀*bv₀) • (1 : M2 Rat)-((b₀.z+1)*bv₀) • Bo₀)
  have hN : MatAt C N N₀ := cache C (matrix_sub C
    (matrix_smul C hcoef (matrix_one C)) (matrix_smul C hcoef' hBo))
  have hAdj : MatAt C (Receiving.adj N) (Receiving.adj N₀) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Receiving.adj,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals first | exact hN _ _ | exact RegularAt.neg C (hN _ _)
  have hlv0 : lv₀≠0 := by
    change (gauge b₀).lv≠0
    rw [GraphReflection.gauge_lv b₀ h₀]
    exact div_ne_zero h₀.oddScalar (mul_ne_zero h₀.refl hz1)
  have hVo : MatAt C (Receiving.cache (lv⁻¹ • Receiving.adj N))
      (Receiving.cache (lv₀⁻¹ • Receiving.adj N₀)) :=
    cache C (matrix_smul C (RegularAt.inv C hlv hlv0) hAdj)
  have hJ : MatAt C (!![0,-p.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := hp.A
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩


theorem graph_open : GraphOpen b := by
  have hA := hb.A; have hT := hb.T; have hz := hb.z
  have hw := w_regular C hb h₀
  have hY : MatAt C (graphY b.A b.T b.z b.y b.c)
      (graphY b₀.A b₀.T b₀.z b₀.y b₀.c) :=
    matrix_add C (matrix_smul C hb.z (rawP_regular C hb h₀))
      (matrix_smul C hb.y (rawQ_regular C hb h₀))
  have hYo : MatAt C (had b.physical (graphY b.A b.T b.z b.y b.c))
      (had b₀.physical (graphY b₀.A b₀.T b₀.z b₀.y b₀.c)) :=
    fun i j => RegularAt.mul C (hY i j) (had_regular C hb h₀ i j)
  have hF : At C (F b.physical) (F b₀.physical) := by
    simp [F,dn,hn,BN,Receiving.tr,Receiving.det,PhysicalSource.L]
    regular_scalar
  have hL : At C (lvN b.physical) (lvN b₀.physical) := by
    simp [lvN,F,dn,hn,BN,Receiving.tr,Receiving.det,PhysicalSource.L]
    regular_scalar
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular C hb h₀
  exact ⟨physical_open C hb h₀,
    nonzero C (RegularAt.add C hA hT) h₀.plus,
    nonzero C (RegularAt.sub C hA hT) h₀.minus,
    nonzero C (RegularAt.add C hT (RegularAt.one C)) h₀.Tp,
    nonzero C (graphDen_regular C hb) h₀.g1,
    nonzero C (matrix_det C hY) h₀.evenGraph,
    nonzero C (matrix_det C hYo) h₀.oddGraph,
    nonzero C hF h₀.refl,nonzero C hL h₀.oddScalar,
    nonzero C (matrix_det C (matrix_mul C hV hJ)) h₀.evenFrame,
    nonzero C (matrix_det C (matrix_mul C hVo hJ)) h₀.oddFrame⟩

end
end Brent.Paper2.Nonlinear.Receiving.GraphOpenTransport
