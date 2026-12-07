import Brent.Paper2.Residual.RelativeEvenDerivative

/-! The reference graph and the moving graph have zero jets in
the ruling and receiving directions. This proves the derivative
of their relative lower transport is zero, not merely that its
marked value is the identity. -/
namespace Brent.Paper2.Residual.RelativeFixedFrame
open scoped BigOperators
open MvPowerSeries Nonlinear
open RelativeJetArithmetic RelativeFixedGraphJets
open RelativeSourceSubstitution (Source K ctx)
open RelativeGraphSource
open RelativeFrame RelativeFrameAt
noncomputable section

section Reference
variable (direction : Fin 3)

theorem A_regular : Fixed direction referenceBase.A Receiving.anchorBase.A :=
  ref_fixed direction 0
theorem T_regular : Fixed direction referenceBase.T Receiving.anchorBase.T :=
  ref_fixed direction 1
theorem z_regular : Fixed direction referenceBase.z Receiving.anchorBase.z :=
  ref_fixed direction 4
theorem y_regular : Fixed direction referenceBase.y Receiving.anchorBase.y :=
  ref_fixed direction 5
theorem c_regular : Fixed direction referenceBase.c Receiving.anchorBase.c := by
  refine ⟨RelativeGraphSource.c_regular referenceBase reference_marked,?_⟩
  rw [d_congr direction _ (show Nonlinear.RegularAt.At ctx (ctx.emb commonC)
      Receiving.anchorBase.c from ⟨commonC,rfl,by rw [commonC_mark,Receiving.anchor_c]⟩)
    reference_common_modulus,d_of_series direction commonC]
  exact RelativeSourceJets.baseMap_first direction _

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

theorem rawP_regular :
    MatAt direction (MarkedGraph.rawP referenceBase.A referenceBase.T referenceBase.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c) := by
  have hA := A_regular direction
  have hT := T_regular direction
  have hc := c_regular direction
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawP,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem rawQ_regular :
    MatAt direction (MarkedGraph.rawQ referenceBase.A referenceBase.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular direction
  have hT := T_regular direction
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.rawQ,ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem had_regular :
    MatAt direction (MarkedGraph.had referenceBase.A referenceBase.T)
      (MarkedGraph.had Receiving.anchorBase.A Receiving.anchorBase.T) := by
  have hA := A_regular direction
  have hT := T_regular direction
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.had,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem gauge_regular : GaugeAt direction (Receiving.gauge referenceBase)
    (Receiving.gauge Receiving.anchorBase) := by
  let b₀ := Receiving.anchorBase
  let Q := MarkedGraph.rawQ referenceBase.A referenceBase.T
  let Q₀ := MarkedGraph.rawQ b₀.A b₀.T
  let Y := Receiving.cache (referenceBase.z • MarkedGraph.rawP referenceBase.A referenceBase.T referenceBase.c+referenceBase.y • Q)
  let Y₀ := Receiving.cache (b₀.z • MarkedGraph.rawP b₀.A b₀.T b₀.c+b₀.y • Q₀)
  have hQ : MatAt direction Q Q₀ := rawQ_regular direction
  have hY : MatAt direction Y Y₀ :=
    cache (matrix_add (matrix_smul (z_regular direction) (rawP_regular direction))
      (matrix_smul (y_regular direction) hQ))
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
  let den := 4*d*(referenceBase.z+1)^2-h*h*referenceBase.z*(referenceBase.z+2)
  let den₀ := 4*d₀*(b₀.z+1)^2-h₀*h₀*b₀.z*(b₀.z+2)
  have hz := z_regular direction
  have hden : Fixed direction den den₀ := by
    dsimp only [den,den₀]
    regular_scalar
  let av := -2*d*(referenceBase.z+1)*(referenceBase.z+2)/den
  let av₀ := -2*d₀*(b₀.z+1)*(b₀.z+2)/den₀
  let bv := h*referenceBase.z*(referenceBase.z+2)/den
  let bv₀ := h₀*b₀.z*(b₀.z+2)/den₀
  have ha : Fixed direction av av₀ := by dsimp only [av,av₀]; regular_scalar
  have hb : Fixed direction bv bv₀ := by dsimp only [bv,bv₀]; regular_scalar
  have hV : MatAt direction
      (Receiving.cache ((1+av) • (1 : M2 K)+bv • B))
      (Receiving.cache ((1+av₀) • (1 : M2 Rat)+bv₀ • B₀)) :=
    cache (matrix_add (matrix_smul (add (one direction) ha)
      (matrix_one direction)) (matrix_smul hb hB))
  let Had := MarkedGraph.had referenceBase.A referenceBase.T
  let Had₀ := MarkedGraph.had b₀.A b₀.T
  have hHad : MatAt direction Had Had₀ := had_regular direction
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
  let lv := 1+2*av+referenceBase.z*h*bv/(referenceBase.z+1)
  let lv₀ := 1+2*av₀+b₀.z*h₀*bv₀/(b₀.z+1)
  have hlv : Fixed direction lv lv₀ := by dsimp only [lv,lv₀]; regular_scalar
  have hcoef : Fixed direction (1+av+h*bv) (1+av₀+h₀*bv₀) := by regular_scalar
  have hcoef' : Fixed direction ((referenceBase.z+1)*bv) ((b₀.z+1)*bv₀) := by regular_scalar
  let N := Receiving.cache ((1+av+h*bv) • (1 : M2 K)-((referenceBase.z+1)*bv) • Bo)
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
  have hJ : MatAt direction (!![0,-referenceBase.A;1,0] : M2 K) (!![0,-b₀.A;1,0] : M2 Rat) := by
    intro i j
    have hA := A_regular direction
    fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar
  exact ⟨hB,hBo,hV,hVo,hJ,ht,hd,ha,hb,hlv⟩


end Reference

section Frame
variable (j : Fin 3)

theorem graph_even_fixed (p : Receiving.GraphBase K)
    (hz : Fixed j p.z Receiving.anchorBase.z)
    (hy : Fixed j p.y Receiving.anchorBase.y)
    (hP : MatAt j (MarkedGraph.rawP p.A p.T p.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c))
    (hQ : MatAt j (MarkedGraph.rawQ p.A p.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T)) :
    MatAt j (OriginalTotal.graphEven p.A p.T p.c p.z p.y)
      (OriginalTotal.graphEven Receiving.anchorBase.A Receiving.anchorBase.T
        Receiving.anchorBase.c Receiving.anchorBase.z Receiving.anchorBase.y) :=
  matrix_add (matrix_smul hz hP) (matrix_smul hy hQ)

theorem graph_fixed (p : Receiving.GraphBase K)
    (hz : Fixed j p.z Receiving.anchorBase.z)
    (hy : Fixed j p.y Receiving.anchorBase.y)
    (hP : MatAt j (MarkedGraph.rawP p.A p.T p.c)
      (MarkedGraph.rawP Receiving.anchorBase.A Receiving.anchorBase.T Receiving.anchorBase.c))
    (hQ : MatAt j (MarkedGraph.rawQ p.A p.T)
      (MarkedGraph.rawQ Receiving.anchorBase.A Receiving.anchorBase.T))
    (hHad : MatAt j (MarkedGraph.had p.A p.T)
      (MarkedGraph.had Receiving.anchorBase.A Receiving.anchorBase.T)) :
    MatAt j (graphMatrix p) (graphMatrix Receiving.anchorBase) := by
  have he := graph_even_fixed j p hz hy hP hQ
  intro i k
  unfold graphMatrix OriginalTotal.graph
  split
  · split
    · exact he _ _
    · exact div (mul (he _ _) (hHad _ _)) (add hz (one j)) (by decide)
  · exact zero j

theorem blockdiag_fixed {A B : Matrix (Fin 2) (Fin 2) K}
    {A₀ B₀ : Matrix (Fin 2) (Fin 2) Rat}
    (ha : MatAt j A A₀) (hb : MatAt j B B₀) :
    MatAt j (Receiving.blockdiag A B) (Receiving.blockdiag A₀ B₀) := by
  intro i k
  unfold Receiving.blockdiag
  split
  · split
    · exact ha _ _
    · exact hb _ _
  · exact zero j

theorem lower_frame_fixed (p : Receiving.GraphBase K)
    (hg : GaugeAt j (Receiving.gauge p) (Receiving.gauge Receiving.anchorBase)) :
    MatAt j (lowerFrame p) (lowerFrame Receiving.anchorBase) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := hg
  exact blockdiag_fixed j (matrix_inv (matrix_mul hV hJ) (by decide))
    (matrix_inv (matrix_mul hVo hJ) (by decide))

theorem reference_lower_fixed :
    MatAt j (lowerGraph referenceBase) (lowerGraph Receiving.anchorBase) :=
  matrix_mul (lower_frame_fixed j _ (gauge_regular j))
    (graph_fixed j _ (z_regular j) (y_regular j) (rawP_regular j)
      (rawQ_regular j) (had_regular j))

theorem moving_lower_fixed (hj : j≠0) :
    MatAt j (lowerGraph movingBase) (lowerGraph Receiving.anchorBase) :=
  matrix_mul (lower_frame_fixed j _ (RelativeFixedGraphJets.gauge_regular j hj))
    (graph_fixed j _ (RelativeFixedGraphJets.z_regular j hj)
      (RelativeFixedGraphJets.y_regular j hj) (RelativeFixedGraphJets.rawP_regular j hj)
      (RelativeFixedGraphJets.rawQ_regular j hj) (RelativeFixedGraphJets.had_regular j hj))

theorem movingInverse_d (hj : j≠0) :
    dmat j RelativeFrameAt.movingInverse_regular=0 := by
  have hm := matrix_inv (moving_lower_fixed j hj) RelativeTransport.lowerGraph_anchor_nonzero
  have he : Receiving.inv (lowerGraph movingBase)=(↑movingUnit⁻¹ : RelativeFrame.M (K:=K)) := by
    apply Receiving.inv_of_left
    rw [← movingUnit_val,Units.inv_mul]
  have hr : Receiving.inv (lowerGraph Receiving.anchorBase)=
      (↑anchorUnit⁻¹ : RelativeFrame.M (K:=Rat)) := by
    apply Receiving.inv_of_left
    rw [← anchorUnit_val,Units.inv_mul]
  rw [he,hr] at hm
  exact matrix_derivative hm _

theorem lowerRight_d (hj : j≠0) :
    dmat j RelativeFrameAt.lowerRight_regular=0 := by
  rw [dmat_congr j _ (RegularAt.matrix_mul ctx
    (RelativeFrameAt.lowerGraph_regular referenceBase reference_marked)
    movingInverse_regular) rfl,dmat_mul,
    matrix_derivative (reference_lower_fixed j) _,movingInverse_d j hj]
  simp

end Frame
end
end Brent.Paper2.Residual.RelativeFixedFrame
