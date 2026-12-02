import Brent.Paper2.Nonlinear.GraphCertificateInterpolation
import Brent.Paper2.Nonlinear.GraphCertificateSecants
import Brent.Paper2.Nonlinear.OrderedCoverPhysicalUnitsGraph

/-! Reuse the source regular-lift calculations at the six exact
C161 chord points. All residue tests concern nonvanishing of
specific source denominators or reference determinants, never
vanishing of a characteristic-zero cross coefficient. -/
namespace Brent.Paper2.Nonlinear.Receiving.GraphCertificate.MovedRegular
open scoped BigOperators
open GraphAxisCertificate ModularRegularAt PhysicalSource
open GraphReflection (BN hn dn lvN)
open RankSource (anchor E)
noncomputable section
local instance : Fact (Nat.Prime 1021) := ⟨by decide⟩
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

def markedBase (n : Fin 7) : GraphBase E :=
  Fin.cases anchor (fun i : Fin 6 =>
    let p := samples anchor.z (gauge anchor).h (gauge anchor).d i
    movedBase anchor p.1 p.2) n

variable {S F : Type*} [CommRing S] [Field F] [CharZero F] [DecidableEq F]

structure SourceAt (C : Context S F E) (src : GraphBase F)
    (b0 : GraphBase E) : Prop where
  A : At C src.A b0.A
  T : At C src.T b0.T
  s : At C src.s b0.s
  r : At C src.r b0.r
  z : At C src.z b0.z
  y : At C src.y b0.y

theorem ne_of_at (C : Context S F E) {x : F} {a : E}
    (h : At C x a) (ha : a≠0) : x≠0 := by
  obtain ⟨r,hr,hm⟩ := h
  intro hx
  have hz : C.emb r=C.emb 0 := by rw [hr,hx,map_zero]
  have he : r=0 := C.inj hz
  exact ha (by rw [← hm,he,map_zero])

def GaugeAt (C : Context S F E) (g : Receiving.Gauge F)
    (g₀ : Receiving.Gauge E) : Prop :=
  MatAt C g.B g₀.B ∧ MatAt C g.Bo g₀.Bo ∧
  MatAt C g.V g₀.V ∧ MatAt C g.Vo g₀.Vo ∧ MatAt C g.J g₀.J ∧
  At C g.h g₀.h ∧ At C g.d g₀.d ∧ At C g.av g₀.av ∧
  At C g.bv g₀.bv ∧ At C g.lv g₀.lv

variable (C : Context S F E) (n : Fin 7) (src : GraphBase F)
variable (hsrc : SourceAt C src (markedBase n))
include hsrc

local macro "sample_scalar" : tactic =>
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
    | (match goal with | k : Fin 7 ⊢ _ => fin_cases k <;> decide)))

theorem A_regular : At C src.A (markedBase n).A := hsrc.A
theorem T_regular : At C src.T (markedBase n).T := hsrc.T
theorem s_regular : At C src.s (markedBase n).s := hsrc.s
theorem r_regular : At C src.r (markedBase n).r := hsrc.r
theorem z_regular : At C src.z (markedBase n).z := hsrc.z
theorem y_regular : At C src.y (markedBase n).y := hsrc.y

theorem w_regular : At C src.physical.w (markedBase n).physical.w := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  have hz := z_regular C n src hsrc
  have hy := y_regular C n src hsrc
  change At C (4*src.A*src.T*src.y/(src.A+src.T)^2-src.z)
    (4*(markedBase n).A*(markedBase n).T*(markedBase n).y/((markedBase n).A+(markedBase n).T)^2-(markedBase n).z)
  sample_scalar

theorem c_regular : At C src.c (markedBase n).c := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  have hz := z_regular C n src hsrc
  have hy := y_regular C n src hsrc
  unfold GraphBase.c ActualGraph.cgraph ActualGraph.g1 ActualGraph.g0
    ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  sample_scalar

theorem physical_regular (g : Fin 2) (h i j : Fin 4) :
    let b := if g=0 then src.physical else PhysicalSource.flip src.physical
    let b₀ := if g=0 then (markedBase n).physical else
      PhysicalSource.flip (markedBase n).physical
    At C (PhysicalSource.H b h i j) (PhysicalSource.H b₀ h i j) ∧
    At C (PhysicalSource.E b h j) (PhysicalSource.E b₀ h j) := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  have hs := s_regular C n src hsrc
  have hr := r_regular C n src hsrc
  have hz := z_regular C n src hsrc
  have hw := w_regular C n src hsrc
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
    sample_scalar

theorem donor_regular (h : Fin 4) :
    MatAt C (PhysicalSource.D src.physical h)
      (PhysicalSource.D (markedBase n).physical h) := by
  intro i j
  unfold PhysicalSource.D PhysicalSource.graded
  split
  · let g : Fin 2 := if i.val<4 then 0 else 1
    let a := Fin.ofNat 4 i.val
    let b := Fin.ofNat 4 j.val
    have hh := physical_regular C n src hsrc g h a b
    unfold PhysicalSource.donor PhysicalSource.diag
    by_cases hgrade : i.val<4 <;> by_cases hd : a=b <;>
      simp [g,hgrade,a,b,hd] at hh ⊢
    all_goals first
      | exact ModularRegularAt.sub C hh.1 hh.2
      | exact ModularRegularAt.sub C hh.1 (ModularRegularAt.zero C)
  · exact ModularRegularAt.zero C

theorem rawP_regular :
    MatAt C (MarkedGraph.rawP src.A src.T src.c)
      (MarkedGraph.rawP (markedBase n).A (markedBase n).T (markedBase n).c) := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  have hc := c_regular C n src hsrc
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> sample_scalar

theorem rawQ_regular :
    MatAt C (MarkedGraph.rawQ src.A src.T)
      (MarkedGraph.rawQ (markedBase n).A (markedBase n).T) := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> sample_scalar

theorem had_regular :
    MatAt C (MarkedGraph.had src.A src.T)
      (MarkedGraph.had (markedBase n).A (markedBase n).T) := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.had,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> sample_scalar

theorem gauge_regular : GaugeAt C (Receiving.gauge src)
    (Receiving.gauge (markedBase n)) := by
  let b₀ := (markedBase n)
  let Q := MarkedGraph.rawQ src.A src.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (src.z • MarkedGraph.rawP src.A src.T src.c+src.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt C Q Q₀ := rawQ_regular C n src hsrc
  have hY : MatAt C Y Y₀ :=
    cache C (matrix_add C (matrix_smul C (z_regular C n src hsrc) (rawP_regular C n src hsrc))
      (matrix_smul C (y_regular C n src hsrc) hQ))
  have hYi : MatAt C (Receiving.inv Y) (Receiving.inv Y₀) :=
    matrix_inv C hY (by fin_cases n <;> decide)
  let B := Receiving.cache (Q*Receiving.inv Y)
  let B₀ := Receiving.cache (Q₀*Receiving.inv Y₀)
  have hB : MatAt C B B₀ := cache C (matrix_mul C hQ hYi)
  have ht : At C (Receiving.tr B) (Receiving.tr B₀) := by
    exact ModularRegularAt.add C (hB 0 0) (hB 1 1)
  have hd : At C (Receiving.det B) (Receiving.det B₀) := by
    exact ModularRegularAt.sub C (ModularRegularAt.mul C (hB 0 0) (hB 1 1))
      (ModularRegularAt.mul C (hB 0 1) (hB 1 0))
  let h := Receiving.tr B
  let h₀ := Receiving.tr B₀
  let d := Receiving.det B
  let d₀ := Receiving.det B₀
  let den := 4*d*(src.z+1)^2-h*h*src.z*(src.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular C n src hsrc
  have hden : At C den den₀ := by
    dsimp only [den,den₀]
    sample_scalar
  let av := -2*d*(src.z+1)*(src.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*src.z*(src.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : At C av av₀ := by dsimp only [av,av₀]; sample_scalar
  have hb : At C bv bv₀ := by dsimp only [bv,bv₀]; sample_scalar
  have hV : MatAt C
      (Receiving.cache ((1+av) • (1 : Matrix (Fin 2) (Fin 2) F)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : Matrix (Fin 2) (Fin 2) E)+bv₀ • B₀)) :=
    cache C (matrix_add C (matrix_smul C (ModularRegularAt.add C (one C) ha)
      (matrix_one C)) (matrix_smul C hb hB))
  let Had := MarkedGraph.had src.A src.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt C Had Had₀ := had_regular C n src hsrc
  let Yo : Matrix (Fin 2) (Fin 2) F := fun i j => Y i j*Had i j
  let Yo₀ : Matrix (Fin 2) (Fin 2) E := fun i j => Y₀ i j*Had₀ i j
  let Qo : Matrix (Fin 2) (Fin 2) F := fun i j => Q i j*Had i j
  let Qo₀ : Matrix (Fin 2) (Fin 2) E := fun i j => Q₀ i j*Had₀ i j
  have hYo : MatAt C Yo Yo₀ := fun i j => ModularRegularAt.mul C (hY i j) (hHad i j)
  have hQo : MatAt C Qo Qo₀ := fun i j => ModularRegularAt.mul C (hQ i j) (hHad i j)
  let Bo := Receiving.cache (Qo*Receiving.inv Yo)
  let Bo₀ := Receiving.cache (Qo₀*Receiving.inv Yo₀)
  have hBo : MatAt C Bo Bo₀ := cache C (matrix_mul C hQo
    (matrix_inv C hYo (by fin_cases n <;> decide)))
  let lv := 1+2*av+src.z*h*bv/(src.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : At C lv lv₀ := by dsimp only [lv,lv₀]; sample_scalar
  have hcoef : At C (1+av+h*bv) (1+av₀+h₀*bv₀) := by sample_scalar
  have hcoef' : At C ((src.z+1)*bv) ((b₀.z+1)*bv₀) := by sample_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : Matrix (Fin 2) (Fin 2) F)-((src.z+1)*bv) • Bo)
  let N₀ := Receiving.cache ((1+av₀+h₀*bv₀) • (1 : Matrix (Fin 2) (Fin 2) E)-((b₀.z+1)*bv₀) • Bo₀)
  have hN : MatAt C N N₀ := cache C (matrix_sub C
    (matrix_smul C hcoef (matrix_one C)) (matrix_smul C hcoef' hBo))
  have hAdj : MatAt C (Receiving.adj N) (Receiving.adj N₀) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Receiving.adj,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const]
    all_goals first | exact hN _ _ | exact ModularRegularAt.neg C (hN _ _)
  have hVo : MatAt C (Receiving.cache (lv⁻¹ • Receiving.adj N))
      (Receiving.cache (lv₀⁻¹ • Receiving.adj N₀)) :=
    cache C (matrix_smul C (ModularRegularAt.inv C hlv (by fin_cases n <;> decide)) hAdj)
  have hJ : MatAt C (!![0,-src.A;1,0] : Matrix (Fin 2) (Fin 2) F) (!![0,-b₀.A;1,0] : Matrix (Fin 2) (Fin 2) E) := by
    intro i j
    have hA := A_regular C n src hsrc
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> sample_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩

theorem physical_G_regular :
    At C (PhysicalSource.G src.physical)
      (PhysicalSource.G (markedBase n).physical) := by
  have hA : At C src.physical.A (markedBase n).physical.A := A_regular C n src hsrc
  have hT : At C src.physical.T (markedBase n).physical.T := T_regular C n src hsrc
  have hz : At C src.physical.z (markedBase n).physical.z := z_regular C n src hsrc
  have hw := w_regular C n src hsrc
  unfold PhysicalSource.G PhysicalSource.G0 PhysicalSource.k
  sample_scalar

theorem physical_open : PhysicalSource.UnitOpen src.physical := by
  have hA : At C src.physical.A (markedBase n).physical.A := A_regular C n src hsrc
  have hT : At C src.physical.T (markedBase n).physical.T := T_regular C n src hsrc
  have hs : At C src.physical.s (markedBase n).physical.s := s_regular C n src hsrc
  have hr : At C src.physical.r (markedBase n).physical.r := r_regular C n src hsrc
  have hz : At C src.physical.z (markedBase n).physical.z := z_regular C n src hsrc
  have hw := w_regular C n src hsrc
  have h1 := ModularRegularAt.one C
  have h2 := ModularRegularAt.nat C 2
  exact ⟨ne_of_at C hA (by fin_cases n <;> decide), ne_of_at C hT (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C hA h1) (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C hA
      (ModularRegularAt.pow C hT 2)) (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C hs hr) (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C
      (ModularRegularAt.mul C hs hr) h1) (by fin_cases n <;> decide),
    ne_of_at C hz (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C hz h1) (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C hz h2) (by fin_cases n <;> decide),
    ne_of_at C hw (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C hw hz) (by fin_cases n <;> decide),
    ne_of_at C (physical_G_regular C n src hsrc) (by fin_cases n <;> decide)⟩

theorem donor_reference :
    (PhysicalSource.D src.physical 1).det ≠ 0 :=
  ne_of_at C (matrix_det C (donor_regular C n src hsrc 1)) (by fin_cases n <;> decide)

theorem graph_g1_regular :
    At C (ActualGraph.g1 src.A src.T src.z src.y)
      (ActualGraph.g1 (markedBase n).A (markedBase n).T (markedBase n).z (markedBase n).y) := by
  have hA := A_regular C n src hsrc
  have hT := T_regular C n src hsrc
  have hz := z_regular C n src hsrc
  have hy := y_regular C n src hsrc
  unfold ActualGraph.g1 ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  sample_scalar

theorem graphY_regular :
    MatAt C (graphY src.A src.T src.z src.y src.c)
      (graphY (markedBase n).A (markedBase n).T (markedBase n).z (markedBase n).y (markedBase n).c) :=
  matrix_add C (matrix_smul C (z_regular C n src hsrc) (rawP_regular C n src hsrc))
    (matrix_smul C (y_regular C n src hsrc) (rawQ_regular C n src hsrc))

theorem graphY_odd_regular :
    MatAt C
      (Receiving.GraphReflection.had src.physical
        (graphY src.A src.T src.z src.y src.c))
      (Receiving.GraphReflection.had (markedBase n).physical
        (graphY (markedBase n).A (markedBase n).T (markedBase n).z (markedBase n).y (markedBase n).c)) :=
  fun i j => ModularRegularAt.mul C (graphY_regular C n src hsrc i j) (had_regular C n src hsrc i j)

theorem BN_regular :
    MatAt C (BN src.physical) (BN (markedBase n).physical) := by
  have hA : At C src.physical.A (markedBase n).physical.A := A_regular C n src hsrc
  have hT : At C src.physical.T (markedBase n).physical.T := T_regular C n src hsrc
  have hz : At C src.physical.z (markedBase n).physical.z := z_regular C n src hsrc
  have hw := w_regular C n src hsrc
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [BN,PhysicalSource.L,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> sample_scalar

theorem hn_regular :
    At C (hn src.physical) (hn (markedBase n).physical) :=
  ModularRegularAt.add C (BN_regular C n src hsrc 0 0) (BN_regular C n src hsrc 1 1)

theorem dn_regular :
    At C (dn src.physical) (dn (markedBase n).physical) :=
  ModularRegularAt.sub C
    (ModularRegularAt.mul C (BN_regular C n src hsrc 0 0) (BN_regular C n src hsrc 1 1))
    (ModularRegularAt.mul C (BN_regular C n src hsrc 0 1) (BN_regular C n src hsrc 1 0))

theorem reflection_regular :
    At C (Receiving.GraphReflection.F src.physical)
      (Receiving.GraphReflection.F (markedBase n).physical) := by
  have hz : At C src.physical.z (markedBase n).physical.z := z_regular C n src hsrc
  have hd := dn_regular C n src hsrc
  have hh := hn_regular C n src hsrc
  unfold Receiving.GraphReflection.F
  sample_scalar

theorem odd_scalar_regular :
    At C (lvN src.physical) (lvN (markedBase n).physical) := by
  have hz : At C src.physical.z (markedBase n).physical.z := z_regular C n src hsrc
  have hd := dn_regular C n src hsrc
  have hh := hn_regular C n src hsrc
  have hf := reflection_regular C n src hsrc
  unfold lvN
  sample_scalar

theorem graph_open : Receiving.GraphReflection.GraphOpen src := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := gauge_regular C n src hsrc
  exact ⟨physical_open C n src hsrc,
    ne_of_at C (ModularRegularAt.add C (A_regular C n src hsrc) (T_regular C n src hsrc)) (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.sub C (A_regular C n src hsrc) (T_regular C n src hsrc)) (by fin_cases n <;> decide),
    ne_of_at C (ModularRegularAt.add C (T_regular C n src hsrc)
      (ModularRegularAt.one C)) (by fin_cases n <;> decide),
    ne_of_at C (graph_g1_regular C n src hsrc) (by fin_cases n <;> decide),
    ne_of_at C (matrix_det C (graphY_regular C n src hsrc)) (by fin_cases n <;> decide),
    ne_of_at C (matrix_det C (graphY_odd_regular C n src hsrc)) (by fin_cases n <;> decide),
    ne_of_at C (reflection_regular C n src hsrc) (by fin_cases n <;> decide),
    ne_of_at C (odd_scalar_regular C n src hsrc) (by fin_cases n <;> decide),
    ne_of_at C (matrix_det C (matrix_mul C hV hJ)) (by fin_cases n <;> decide),
    ne_of_at C (matrix_det C (matrix_mul C hVo hJ)) (by fin_cases n <;> decide)⟩

theorem donor_delta_nonzero : DonorAlgebra.delta src.physical ≠ 0 :=
  Receiving.ActualDonorUnits.delta_of_reference _ (physical_open C n src hsrc) (donor_reference C n src hsrc)

end
end Brent.Paper2.Nonlinear.Receiving.GraphCertificate.MovedRegular
