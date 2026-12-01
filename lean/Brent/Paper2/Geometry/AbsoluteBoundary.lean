import Brent.Paper2.Geometry.AbsoluteRawDescent
import Brent.Paper2.MarkedGraph

/-! Reciprocal chart at the original marked point, not at the relative
rank-84 anchor. In this chart the inverse graph tends to zero although
the graph itself has a pole. The receiving-cubic component comparison
is not asserted here. -/
namespace Brent.Paper2.Geometry.AbsoluteBoundary
open MvPowerSeries Nonlinear RegularAt
open Residual RelativeFrame RelativeTransport
open AbsoluteRawDescent
open scoped BigOperators

abbrev R := RelativeTarget.BaseRing
abbrev K := RelativeTarget.K
noncomputable abbrev ctx := RelativeTarget.ctx

def mark : Fin 6 → Rat := ![1,1,1,1,0,-2]
noncomputable def series (i : Fin 6) : R := C (mark i)+X i
noncomputable def param (i : Fin 6) : K := ctx.emb (series i)
theorem param_regular (i : Fin 6) : At ctx (param i) (mark i) :=
  ⟨series i,rfl,by simp [series,ctx,RelativeTarget.ctx]⟩

noncomputable def A := param 0
noncomputable def T := param 1
noncomputable def s := param 2
noncomputable def r := param 3
noncomputable def v := param 4
noncomputable def k := param 5
noncomputable def z := ActualGraph.regZ v k
noncomputable def c := ActualGraph.regC A T v k
noncomputable def y := (z+1)/v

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

theorem A_regular : At ctx A 1 := param_regular 0
theorem T_regular : At ctx T 1 := param_regular 1
theorem s_regular : At ctx s 1 := param_regular 2
theorem r_regular : At ctx r 1 := param_regular 3
theorem v_regular : At ctx v 0 := param_regular 4
theorem k_regular : At ctx k (-2) := param_regular 5

theorem v_ne : v≠0 := by
  unfold v param series
  change ctx.emb (C (0:Rat)+X (4:Fin 6))≠0
  simpa using (show ctx.emb (X (4:Fin 6))≠0 from
    fun h => X_ne_zero _ (ctx.inj (by simpa using h)))

theorem z_regular : At ctx z (-2) := by
  have h := v_regular
  have hk := k_regular
  change At ctx (-2+v^2*k) (-2+0^2*(-2))
  regular_scalar

theorem c_regular : At ctx c 1 := by
  have ha := A_regular
  have ht := T_regular
  have hv := v_regular
  have hk := k_regular
  rw [← ActualGraph.marked_c]
  unfold c ActualGraph.regC ActualGraph.regG0 ActualGraph.regG1
    ActualGraph.regZ ActualGraph.q ActualGraph.κbase ActualGraph.pencil
  regular_scalar

theorem c_binding : ActualGraph.cgraph A T z y=c := by
  exact ActualGraph.reciprocal_c A T v k v_ne

/-- The cancelled reciprocal graph. All its denominators are
nonzero at the original rational mark. -/
noncomputable def L : RelativeFrame.M (K:=K) :=
  Receiving.blockdiag (MarkedGraph.regularEven A T c v z)
    (MarkedGraph.regularOdd A T c v z)

def Lmark : RelativeFrame.M (K:=Rat) :=
  Receiving.blockdiag !![0,1;-1,0] (1:Matrix (Fin 2) (Fin 2) Rat)

theorem Lmark_det : Lmark.det=1 := by decide

theorem even_regular :
    MatAt ctx (MarkedGraph.regularEven A T c v z)
      (MarkedGraph.regularEven 1 1 1 0 (-2)) := by
  have ha := A_regular
  have ht := T_regular
  have hc := c_regular
  have hv := v_regular
  have hz := z_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.regularEven,MarkedGraph.entry00,
      MarkedGraph.entry01,MarkedGraph.entry10,MarkedGraph.entry11,
      ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem odd_regular :
    MatAt ctx (MarkedGraph.regularOdd A T c v z)
      (MarkedGraph.regularOdd 1 1 1 0 (-2)) := by
  have ha := A_regular
  have ht := T_regular
  have hc := c_regular
  have hv := v_regular
  have hz := z_regular
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [MarkedGraph.regularOdd,MarkedGraph.entry00,
      MarkedGraph.entry01,MarkedGraph.entry10,MarkedGraph.entry11,
      ActualGraph.q,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.head_cons,Matrix.head_fin_const] <;> regular_scalar

theorem L_regular : MatAt ctx L Lmark := by
  have he := MarkedGraph.marked_even
  have ho := MarkedGraph.marked_odd
  rw [ActualGraph.marked_c] at he ho
  change MarkedGraph.regularEven 1 1 1 0 (-2)=_ at he
  change MarkedGraph.regularOdd 1 1 1 0 (-2)=_ at ho
  have he' := even_regular
  have ho' := odd_regular
  rw [he] at he'
  rw [ho] at ho'
  intro i j
  unfold L Lmark Receiving.blockdiag
  split
  · split
    · exact he' _ _
    · exact ho' _ _
  · exact RegularAt.zero ctx

theorem regular_nonzero {x : K} {q : Rat} (h : At ctx x q)
    (hq : q≠0) : x≠0 := by
  obtain ⟨p,hp,hm⟩ := h
  intro hx
  have hp0 : p=0 := ctx.inj (by rw [hp,hx,map_zero])
  exact hq (by rw [←hm,hp0,map_zero])

theorem A_sub_T_ne : A-T≠0 := by
  intro h
  have h0 : series 0-series 1=0 := ctx.inj (by
    rw [map_sub,map_zero]
    exact h)
  have hh := congrArg (coeff (Finsupp.single (0:Fin 6) 1)) h0
  simp [series,mark] at hh

/-- The reciprocal matrix really is v times the generic graph.
This proves cancellation of the apparent pole before specialization. -/
theorem reciprocal_graph : L=v • OriginalTotal.graph A T c z y := by
  have ht := regular_nonzero T_regular (by decide)
  have ha := regular_nonzero (RegularAt.add ctx A_regular (RegularAt.one ctx)) (by decide)
  have hq := regular_nonzero (RegularAt.pow ctx (RegularAt.add ctx A_regular T_regular) 2) (by decide)
  have htp := regular_nonzero (RegularAt.add ctx T_regular (RegularAt.one ctx)) (by decide)
  have hz := regular_nonzero (RegularAt.add ctx z_regular (RegularAt.one ctx)) (by decide)
  have he := (MarkedGraph.even_eq A T c v z (by norm_num) ht ha hq).symm.trans
    (MarkedGraph.even_reciprocal A T c v z v_ne)
  have ho := (MarkedGraph.odd_eq A T c v z (by norm_num) ht ha hq A_sub_T_ne htp hz).symm
  have hodd : MarkedGraph.regularOdd A T c v z=v • OriginalTotal.graphOdd A T c z y := by
    rw [ho]
    ext i j
    unfold MarkedGraph.rawOdd OriginalTotal.graphOdd
    have hh := congrFun (congrFun (MarkedGraph.even_reciprocal A T c v z v_ne) i) j
    rw [hh]
    simp only [Matrix.smul_apply,smul_eq_mul,OriginalTotal.graphEven,y]
    ring
  ext i j
  unfold L Receiving.blockdiag OriginalTotal.graph
  simp only [Matrix.smul_apply,smul_eq_mul]
  split <;> split <;> simp_all only [Matrix.smul_apply,smul_eq_mul,mul_zero]
  all_goals first | exact congrFun (congrFun he _ ) _ | exact congrFun (congrFun hodd _) _

noncomputable def Yinv : RelativeFrame.M (K:=K) := v • Receiving.inv L

/-- The inverse graph extends regularly and vanishes at the original
mark. The proof uses an actual inverse of a matrix with unit determinant. -/
theorem Yinv_regular : MatAt ctx Yinv (0:RelativeFrame.M (K:=Rat)) := by
  have hi := RegularAt.matrix_inv ctx L_regular (by rw [Lmark_det]; decide)
  simpa [Yinv] using RegularAt.matrix_smul ctx v_regular hi

theorem Yinv_left : Yinv * OriginalTotal.graph A T c z y=1 := by
  obtain ⟨M,hm,hr⟩ := RegularAt.matrix_lift ctx L_regular
  have hM : IsUnit M.det := ctx.unit _ (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hr,Lmark_det]
    decide)
  have hL : L.det≠0 := by
    have hu := hM.map ctx.emb
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hm] at hu
    exact hu.ne_zero
  rw [Yinv,Matrix.smul_mul,← Matrix.mul_smul,← reciprocal_graph,
    Receiving.inv_left L hL]

/-- The rational boundary tensors in the common physical gauge.
The component-membership proof must identify this boundary with the
same generic receiving cubic used to define the compatible prime. -/
noncomputable def H : Half (R:=K) :=
  RelativeFrame.flatten (OriginalTotal.upper ⟨A,T,s,r,0,0⟩)
noncomputable def N : Half (R:=K) :=
  RelativeFrame.flatten (OriginalTotal.lower A T c)

noncomputable def boundaryPhysical (g : Fin 2) : Full (R:=K) :=
  if g=0 then stack H (Yinv*H)
  else stack 0 (N-Yinv*H)

theorem boundary_total :
    boundaryPhysical 0+boundaryPhysical 1=stack H N := by
  unfold boundaryPhysical
  simp only [if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,
    ← stack_add,add_zero]
  congr 1
  abel

noncomputable def boundaryBase : Core.Base → K := OriginalFrames.graphSectionBase A T s r c
noncomputable def boundaryEntries : AbsoluteAggregates.AggregateIndex → K :=
  entries A T s r c boundaryPhysical
noncomputable def boundaryMap : AbsoluteAggregates.P →ₐ[Rat] K :=
  AbsoluteAggregates.evaluation boundaryBase boundaryEntries

end Brent.Paper2.Geometry.AbsoluteBoundary
