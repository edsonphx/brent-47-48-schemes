import Brent.Paper2.Geometry.AbsoluteTransverseImage
import Brent.Paper2.Geometry.AbsoluteSourceBinding
import Brent.Paper2.Residual.RelativeSourceSections

/-! All descent coefficients are regular on the reference base.
The divisor map is applied to series, never to the fraction field
of the ten-variable hull. -/
namespace Brent.Paper2.Geometry.AbsoluteDivisorBinding
open scoped BigOperators
open Nonlinear Residual RegularAt
open RelativeFrame RelativeTransport
open AbsoluteRawDescent AbsoluteGraphDescent
open RelativePivotHull (Hull HullVars)
open RelativeTargetBinding

section Naturality
variable {F E : Type*} [Field F] [Field E] [CharZero F] [CharZero E]
  [DecidableEq F] [DecidableEq E] (f : F →+* E)

theorem graph_natural (b : Receiving.GraphBase F) :
    (graphMatrix b).map f=graphMatrix (mapBase f b) := by
  have he : (OriginalTotal.graphEven b.A b.T b.c b.z b.y).map f=
      OriginalTotal.graphEven (mapBase f b).A (mapBase f b).T
        (mapBase f b).c (mapBase f b).z (mapBase f b).y := by
    unfold OriginalTotal.graphEven
    rw [map_add_mat,map_smul_mat,map_smul_mat,rawP_natural,rawQ_natural]
    rfl
  have ho : (OriginalTotal.graphOdd b.A b.T b.c b.z b.y).map f=
      OriginalTotal.graphOdd (mapBase f b).A (mapBase f b).T
        (mapBase f b).c (mapBase f b).z (mapBase f b).y := by
    ext i j
    simp only [OriginalTotal.graphOdd,Matrix.map_apply,map_div₀,map_mul,map_add,map_one]
    rw [← Matrix.map_apply,he,← Matrix.map_apply,had_natural]
    rfl
  ext i j
  unfold graphMatrix OriginalTotal.graph
  split
  · split
    · exact congrFun (congrFun he _) _
    · exact congrFun (congrFun ho _) _
  · exact map_zero f

theorem blockdiag_natural (A B : Matrix (Fin 2) (Fin 2) F) :
    (Receiving.blockdiag A B).map f=Receiving.blockdiag (A.map f) (B.map f) := by
  ext i j
  unfold Receiving.blockdiag
  split
  · split <;> rfl
  · exact map_zero f

theorem lowerGraph_natural (b : Receiving.GraphBase F) :
    (lowerGraph b).map f=lowerGraph (mapBase f b) := by
  obtain ⟨hV,hVo,hJ⟩ := gauge_natural f b
  unfold lowerGraph lowerFrame
  rw [map_mul_mat,graph_natural,blockdiag_natural,map_inv_mat,map_inv_mat,
    map_mul_mat,map_mul_mat,hV,hVo,hJ]

theorem base_natural (b : Receiving.GraphBase F) :
    f ∘ OriginalFrames.graphSectionBase b.A b.T b.s b.r b.c=
      OriginalFrames.graphSectionBase (mapBase f b).A (mapBase f b).T
        (mapBase f b).s (mapBase f b).r (mapBase f b).c := by
  funext i
  fin_cases i <;>
    simp [OriginalFrames.graphSectionBase,mapBase,map_modulus,map_div₀]

theorem frame0_natural (b : Receiving.GraphBase F) :
    (OriginalFrames.frame0 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).map f=
      OriginalFrames.frame0 (OriginalFrames.graphModuli (mapBase f b).A
        (mapBase f b).T (mapBase f b).s (mapBase f b).r (mapBase f b).c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OriginalFrames.frame0,OriginalFrames.graphModuli,OriginalFrames.d,
      OriginalFrames.n,mapBase,map_modulus,map_div₀]

theorem frame1_natural (b : Receiving.GraphBase F) :
    (OriginalFrames.frame1 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).map f=
      OriginalFrames.frame1 (OriginalFrames.graphModuli (mapBase f b).A
        (mapBase f b).T (mapBase f b).s (mapBase f b).r (mapBase f b).c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OriginalFrames.frame1,OriginalFrames.graphModuli,OriginalFrames.d,
      OriginalFrames.e,mapBase,map_modulus,map_div₀]

theorem frame2_natural (b : Receiving.GraphBase F) :
    (OriginalFrames.frame2 (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).map f=
      OriginalFrames.frame2 (OriginalFrames.graphModuli (mapBase f b).A
        (mapBase f b).T (mapBase f b).s (mapBase f b).r (mapBase f b).c) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [OriginalFrames.frame2,OriginalFrames.graphModuli,OriginalFrames.d,
      OriginalFrames.e,OriginalFrames.n,mapBase,map_modulus,map_div₀]

theorem weight_natural (b : Receiving.GraphBase F) (j : Fin 64) :
    f (weight b.A b.T b.s b.r b.c j)=
      weight (mapBase f b).A (mapBase f b).T (mapBase f b).s
        (mapBase f b).r (mapBase f b).c j := by
  rcases h : colPair j with ⟨i,k⟩
  fin_cases i <;> fin_cases k <;>
    simp [weight,h,OriginalTotal.diagonalG,OriginalTotal.diagonalC,
      OriginalTotal.sign,Fin.ofNat,mapBase,map_modulus,map_div₀]

theorem rightFrame_natural (b : Receiving.GraphBase F) :
    (rightFrame (OriginalFrames.graphModuli b.A b.T b.s b.r b.c)).map f=
      rightFrame (OriginalFrames.graphModuli (mapBase f b).A
        (mapBase f b).T (mapBase f b).s (mapBase f b).r (mapBase f b).c) := by
  ext i j
  simp only [rightFrame,Matrix.map_apply,map_mul]
  rw [← Matrix.map_apply,frame1_natural,← Matrix.map_apply,frame2_natural]

end Naturality

section Linear
variable {R S : Type*} [CommRing R] [CommRing S]

/-- All operations involving the physical variables are polynomial
over the reference coefficients. -/
def descend (P I : RelativeFrame.M (K:=R))
    (F : Matrix (Fin 8) (Fin 8) R) (D : Fin 64 → R)
    (G : Matrix (Fin 64) (Fin 64) R) (T : Full (R:=R)) : Full (R:=R) :=
  let U := unchange T
  let N := I*secondHalf U
  F*(stack (firstHalf U+P*N) N*Matrix.diagonal D)*G

theorem descend_map (f : R →+* S) (P I : RelativeFrame.M (K:=R))
    (F : Matrix (Fin 8) (Fin 8) R) (D : Fin 64 → R)
    (G : Matrix (Fin 64) (Fin 64) R) (T : Full (R:=R)) :
    (descend P I F D G T).map f=
      descend (P.map f) (I.map f) (F.map f) (f ∘ D) (G.map f) (T.map f) := by
  have hU : (unchange T).map f=unchange (T.map f) := by
    ext i j
    by_cases h : i=6 <;> simp [unchange,h,map_sub,map_mul]
  have h1 (U : Full (R:=R)) : (firstHalf U).map f=firstHalf (U.map f) := rfl
  have h2 (U : Full (R:=R)) : (secondHalf U).map f=secondHalf (U.map f) := rfl
  have hd : (Matrix.diagonal D).map f=Matrix.diagonal (f ∘ D) := by
    ext i j
    by_cases h : i=j <;> simp [Matrix.diagonal_apply,h]
  have hs (A B : Half (R:=R)) :
      (stack A B).map f=stack (A.map f) (B.map f) := by
    ext i j
    unfold stack
    split <;> rfl
  unfold descend
  dsimp only
  simp only [Matrix.map_mul,hs,Matrix.map_add,h1,h2,hU,hd]

end Linear

section Regular
open RelativeTarget (BaseRing ctx base)
local notation "b₀" => Receiving.anchorBase
local notation "b" => RelativeTarget.base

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

theorem graph_regular :
    MatAt ctx (graphMatrix b) (graphMatrix b₀) := by
  have he := matrix_add ctx
    (matrix_smul ctx RelativeTarget.z_regular RelativeTarget.rawP_regular)
    (matrix_smul ctx RelativeTarget.y_regular RelativeTarget.rawQ_regular)
  have ho : MatAt ctx (OriginalTotal.graphOdd b.A b.T b.c b.z b.y)
      (OriginalTotal.graphOdd b₀.A b₀.T b₀.c b₀.z b₀.y) := by
    intro i j
    exact RegularAt.div ctx
      (RegularAt.mul ctx (he i j) (RelativeTarget.had_regular i j))
      (RegularAt.add ctx RelativeTarget.z_regular (RegularAt.one ctx)) (by decide)
  intro i j
  unfold graphMatrix OriginalTotal.graph
  split
  · split
    · exact he _ _
    · exact ho _ _
  · exact RegularAt.zero ctx

theorem lowerFrame_regular :
    MatAt ctx (lowerFrame b) (lowerFrame b₀) := by
  obtain ⟨_,_,hV,hVo,hJ,_,_,_,_,_⟩ := RelativeTarget.gauge_regular
  have he := matrix_inv ctx (matrix_mul ctx hV hJ) (by decide)
  have ho := matrix_inv ctx (matrix_mul ctx hVo hJ) (by decide)
  intro i j
  unfold lowerFrame Receiving.blockdiag
  split
  · split
    · exact he _ _
    · exact ho _ _
  · exact RegularAt.zero ctx

theorem inverse_regular :
    MatAt ctx (Receiving.inv (lowerGraph b)) (Receiving.inv (lowerGraph b₀)) :=
  matrix_inv ctx (matrix_mul ctx lowerFrame_regular graph_regular)
    lowerGraph_anchor_nonzero

theorem base_regular (i : Core.Base) :
    At ctx (OriginalFrames.graphSectionBase b.A b.T b.s b.r b.c i)
      (OriginalFrames.graphSectionBase b₀.A b₀.T b₀.s b₀.r b₀.c i) := by
  have ha := RelativeTarget.A_regular
  have ht := RelativeTarget.T_regular
  have hs := RelativeTarget.s_regular
  have hr := RelativeTarget.r_regular
  have hc := RelativeTarget.c_regular
  fin_cases i <;> simp [OriginalFrames.graphSectionBase] <;> regular_scalar

open OriginalFrames in
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem frame0_regular :
    MatAt ctx (frame0 (graphModuli b.A b.T b.s b.r b.c))
      (frame0 (graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)) := by
  have ha := RelativeTarget.A_regular
  have ht := RelativeTarget.T_regular
  have hs := RelativeTarget.s_regular
  have hr := RelativeTarget.r_regular
  have hc := RelativeTarget.c_regular
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame0,graphModuli,d,n] <;> regular_scalar

open OriginalFrames in
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem frame1_regular :
    MatAt ctx (frame1 (graphModuli b.A b.T b.s b.r b.c))
      (frame1 (graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)) := by
  have ha := RelativeTarget.A_regular
  have ht := RelativeTarget.T_regular
  have hs := RelativeTarget.s_regular
  have hr := RelativeTarget.r_regular
  have hc := RelativeTarget.c_regular
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame1,graphModuli,d,e] <;> regular_scalar

open OriginalFrames in
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem frame2_regular :
    MatAt ctx (frame2 (graphModuli b.A b.T b.s b.r b.c))
      (frame2 (graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)) := by
  have ha := RelativeTarget.A_regular
  have ht := RelativeTarget.T_regular
  have hs := RelativeTarget.s_regular
  have hr := RelativeTarget.r_regular
  have hc := RelativeTarget.c_regular
  intro i j
  fin_cases i <;> fin_cases j <;> simp [frame2,graphModuli,d,e,n] <;> regular_scalar

theorem weight_regular (j : Fin 64) :
    At ctx (weight b.A b.T b.s b.r b.c j)
      (weight b₀.A b₀.T b₀.s b₀.r b₀.c j) := by
  have ha := RelativeTarget.A_regular
  have ht := RelativeTarget.T_regular
  have hs := RelativeTarget.s_regular
  have hr := RelativeTarget.r_regular
  have hc := RelativeTarget.c_regular
  rcases h : colPair j with ⟨i,k⟩
  fin_cases i <;> fin_cases k <;>
    simp [weight,h,OriginalTotal.diagonalG,OriginalTotal.diagonalC,
      OriginalTotal.sign,Fin.ofNat] <;> regular_scalar

theorem right_regular :
    MatAt ctx (rightFrame (OriginalFrames.graphModuli b.A b.T b.s b.r b.c))
      (rightFrame (OriginalFrames.graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)) :=
  fun i j => RegularAt.mul ctx (frame1_regular _ _) (frame2_regular _ _)

noncomputable def P : RelativeFrame.M (K:=BaseRing) :=
  fun i j => RegularAt.lift ctx (graph_regular i j)
noncomputable def I : RelativeFrame.M (K:=BaseRing) :=
  fun i j => RegularAt.lift ctx (inverse_regular i j)
noncomputable def F : Matrix (Fin 8) (Fin 8) BaseRing :=
  fun i j => RegularAt.lift ctx (frame0_regular i j)
noncomputable def D : Fin 64 → BaseRing :=
  fun j => RegularAt.lift ctx (weight_regular j)
noncomputable def G : Matrix (Fin 64) (Fin 64) BaseRing :=
  fun i j => RegularAt.lift ctx (right_regular i j)
noncomputable def bases : Core.Base → BaseRing :=
  fun i => RegularAt.lift ctx (base_regular i)

theorem P_emb : P.map ctx.emb=graphMatrix b :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem I_emb : I.map ctx.emb=Receiving.inv (lowerGraph b) :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem F_emb : F.map ctx.emb=OriginalFrames.frame0
    (OriginalFrames.graphModuli b.A b.T b.s b.r b.c) :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem D_emb (j : Fin 64) : ctx.emb (D j)=weight b.A b.T b.s b.r b.c j :=
  RegularAt.lift_emb ctx _
theorem G_emb : G.map ctx.emb=rightFrame
    (OriginalFrames.graphModuli b.A b.T b.s b.r b.c) :=
  Matrix.ext fun i j => RegularAt.lift_emb ctx _
theorem bases_emb (i : Core.Base) :
    ctx.emb (bases i)=OriginalFrames.graphSectionBase b.A b.T b.s b.r b.c i :=
  RegularAt.lift_emb ctx _

/-- Evaluation of the lifted descent coefficients under either
of the two genuine reference-base embeddings. -/
theorem descend_field {E : Type*} [Field E] [CharZero E] [DecidableEq E]
    (f : BaseRing →+* E) (j : RelativeTarget.K →+* E)
    (hj : j.comp ctx.emb=f) (T : Full (R:=E)) :
    descend (P.map f) (I.map f) (F.map f) (f ∘ D) (G.map f) T=
      raw (mapBase j b).A (mapBase j b).T (mapBase j b).s
        (mapBase j b).r (mapBase j b).c (undoReceiver (mapBase j b) T) := by
  have he (x : BaseRing) : f x=j (ctx.emb x) :=
    (DFunLike.congr_fun hj x).symm
  have hp : P.map f=graphMatrix (mapBase j b) := by
    rw [← hj]
    change (P.map ctx.emb).map j=_
    rw [P_emb,graph_natural]
  have hi : I.map f=Receiving.inv (lowerGraph (mapBase j b)) := by
    rw [← hj]
    change (I.map ctx.emb).map j=_
    rw [I_emb,map_inv_mat,lowerGraph_natural]
  have hf : F.map f=OriginalFrames.frame0 (OriginalFrames.graphModuli
      (mapBase j b).A (mapBase j b).T (mapBase j b).s
      (mapBase j b).r (mapBase j b).c) := by
    rw [← hj]
    change (F.map ctx.emb).map j=_
    rw [F_emb,frame0_natural]
  have hd : f ∘ D=weight (mapBase j b).A (mapBase j b).T
      (mapBase j b).s (mapBase j b).r (mapBase j b).c := by
    funext i
    rw [Function.comp_apply,he,D_emb,weight_natural]
  have hg : G.map f=rightFrame (OriginalFrames.graphModuli
      (mapBase j b).A (mapBase j b).T (mapBase j b).s
      (mapBase j b).r (mapBase j b).c) := by
    rw [← hj]
    change (G.map ctx.emb).map j=_
    rw [G_emb,rightFrame_natural]
  rw [hp,hi,hf,hd,hg]
  rfl

theorem bases_field {E : Type*} [Field E] [CharZero E] [DecidableEq E]
    (f : BaseRing →+* E) (j : RelativeTarget.K →+* E)
    (hj : j.comp ctx.emb=f) :
    f ∘ bases=OriginalFrames.graphSectionBase
      (mapBase j b).A (mapBase j b).T (mapBase j b).s
      (mapBase j b).r (mapBase j b).c := by
  rw [← hj]
  funext i
  simp only [Function.comp_apply,RingHom.comp_apply,bases_emb]
  exact congrFun (base_natural j b) i

end Regular

end Brent.Paper2.Geometry.AbsoluteDivisorBinding
