import Brent.Paper2.Geometry.ActualJacobianKernelData
import Brent.Paper2.Geometry.ActualJacobianKernelDecoded
import Brent.Paper2.Rank.DPS48KernelTraceData
import Brent.Paper2.Orbit.DPS48Lower
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Rank equality on the original DPS48 catalogue, independent of the
dimension lower bound and nonlinear source. The upper rank certificate
is a family of 151 exact integral kernel directions. Modular arithmetic
is used only to certify their linear independence. -/
namespace Brent.Paper2.ActualJacobianKernel
open scoped BigOperators
open Brent.PackedRank
open Archive.ActualTransport (split number signed)

def decodeRow (i : Fin 10) : SparseRow.Row :=
  ((split 46 ((packed.getD i.val "").toList.map Char.toNat)).filter
    (fun xs => !xs.isEmpty)).map
      (fun xs => (number (xs.take 2),signed (number (xs.drop 2))))

def dense (i : Fin 10) : Array Int :=
  (decodeRow i).foldl (fun a p => a.set! p.1 p.2) (Array.replicate 2304 0)

/-- The explicitly decoded rows are bound to the original integer decoder
before they are used in either the exact product or the rank replay. -/
def cachedDense (i : Fin 10) : Array Int :=
  ![Decoded.vector0, Decoded.vector1, Decoded.vector2, Decoded.vector3, Decoded.vector4, Decoded.vector5, Decoded.vector6, Decoded.vector7, Decoded.vector8, Decoded.vector9] i

section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem decoded_binding_0 : dense (0 : Fin 10) = Decoded.vector0 := by
  decide +kernel

private theorem decoded_binding_1 : dense (1 : Fin 10) = Decoded.vector1 := by
  decide +kernel

private theorem decoded_binding_2 : dense (2 : Fin 10) = Decoded.vector2 := by
  decide +kernel

private theorem decoded_binding_3 : dense (3 : Fin 10) = Decoded.vector3 := by
  decide +kernel

private theorem decoded_binding_4 : dense (4 : Fin 10) = Decoded.vector4 := by
  decide +kernel

private theorem decoded_binding_5 : dense (5 : Fin 10) = Decoded.vector5 := by
  decide +kernel

private theorem decoded_binding_6 : dense (6 : Fin 10) = Decoded.vector6 := by
  decide +kernel

private theorem decoded_binding_7 : dense (7 : Fin 10) = Decoded.vector7 := by
  decide +kernel

private theorem decoded_binding_8 : dense (8 : Fin 10) = Decoded.vector8 := by
  decide +kernel

private theorem decoded_binding_9 : dense (9 : Fin 10) = Decoded.vector9 := by
  decide +kernel

theorem dense_binding (i : Fin 10) : dense i = cachedDense i := by
  fin_cases i
  · exact decoded_binding_0
  · exact decoded_binding_1
  · exact decoded_binding_2
  · exact decoded_binding_3
  · exact decoded_binding_4
  · exact decoded_binding_5
  · exact decoded_binding_6
  · exact decoded_binding_7
  · exact decoded_binding_8
  · exact decoded_binding_9

end

def transverse (i : Fin 10) (x : V48) : Int :=
  (dense i).getD (variableNumber 48 x).val 0

def row (i : Fin 151) (x : V48) : Int :=
  if h : i.val<141 then Orbit.DPS48.rowInt ⟨i.val,h⟩ x
  else transverse ⟨i.val-141,by omega⟩ x

def KInt : Matrix (Fin 151) V48 Int := row

def original (i : Fin 151) : SparseRow.Row :=
  SparseRow.ofIndexed fun j : Fin 2304 =>
    (j.val,row i ((variableNumber 48).symm j))

theorem original_entry (i : Fin 151) (x : V48) :
    SparseRow.coefficient (variableNumber 48 x).val (original i)=row i x := by
  rw [original,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def trace : Trace 151 2304 151 := build 3 original

/-- The same sparse integer row, without decoding a packed transverse
vector once for each of its 2304 coordinates. -/
def cachedOriginal (i : Fin 151) : SparseRow.Row :=
  if h : i.val < 141 then Orbit.DPS48.original ⟨i.val,h⟩
  else
    let v := cachedDense ⟨i.val - 141, by omega⟩
    SparseRow.ofIndexed fun j : Fin 2304 => (j.val, v.getD j.val 0)

theorem original_eq_cached : original = cachedOriginal := by
  funext i
  by_cases hi : i.val < 141
  · simp only [original, cachedOriginal, row, dif_pos hi, Orbit.DPS48.original]
  · simp only [original, cachedOriginal, row, dif_neg hi, transverse,
      Equiv.apply_symm_apply, dense_binding]

def cachedTrace : Trace 151 2304 151 :=
  traceOfRaw DPS48KernelTraceData.fullRaw

section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- A single exact computation binds the complete cached elimination
output to the original generator (including all operations and owners). -/
private theorem raw_binding :
    buildRaw 3 2304 cachedOriginal = DPS48KernelTraceData.fullRaw := by
  decide +kernel

theorem trace_eq_cached : trace = cachedTrace := by
  unfold trace build cachedTrace
  rw [original_eq_cached, raw_binding]

theorem steps : ∀ i : Fin 151,checkStep 3 original trace i=true := by
  rw [original_eq_cached, trace_eq_cached]
  decide +kernel

theorem pivots : ∀ i : Fin 151,checkPivot 3 trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem cover : ∀ i : Fin 151,checkCover trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

theorem order : ∀ i : Fin 150,checkOrder trace i=true := by
  rw [trace_eq_cached]
  decide +kernel

end

theorem rank_mod3 : (KInt.map (Int.castRingHom (ZMod 3))).rank=151 := by
  rw [Matrix.rank_eq_finrank_span_row]
  have h := rank_of_checks (p:=3) (by decide) (variableNumber 48)
    original trace steps pivots cover (order_of_checks _ order)
  have he : (fun i : Fin 151 => SparseRow.decode (K:=ZMod 3)
      (fun x : V48 => (variableNumber 48 x).val) (original i))=
      fun i x => (row i x : ZMod 3) := by
    funext i x
    rw [SparseRow.decode,original_entry]
  rw [he] at h
  exact h

theorem rank_rat : (KInt.map (Int.castRingHom Rat)).rank=151 := by
  let N := KInt.map (Int.castRingHom (ZMod 3))
  have hN : N.rank=151 := rank_mod3
  obtain ⟨f,g,hdet⟩ := Census.Minors.exists_minor_ne_zero N
    (n:=151) (by rw [hN])
  have hz : ((KInt.submatrix f g).map (Int.castRingHom (ZMod 3))).det≠0 := hdet
  have hrat := Residual.ModularMinor.det_rat_ne_zero_of_int _
    (Residual.ModularMinor.det_int_ne_zero_of_modular _ hz)
  apply le_antisymm
  · simpa using Matrix.rank_le_card_height (KInt.map (Int.castRingHom Rat))
  · by_contra hn
    exact hrat (Census.Minors.det_submatrix_eq_zero _ f g (by omega))

/-- The sparse product contains exactly three summands per term.
This evaluates the full integral Jacobian, not its reduction. -/
def evaluated (i : Fin 151) (e : E48) : Int :=
  ∑ s : Fin 48,
    (dps48Int.v s e.2.1*dps48Int.w s e.2.2*row i (s,.u,e.1)+
     dps48Int.u s e.1*dps48Int.w s e.2.2*row i (s,.v,e.2.1)+
     dps48Int.u s e.1*dps48Int.v s e.2.1*row i (s,.w,e.2.2))

theorem sum_modes (f : Mode → Int) : (∑ m,f m)=f .u+f .v+f .w := by
  rw [show (Finset.univ : Finset Mode)={.u,.v,.w} by decide]
  simp [add_assoc]

theorem evaluated_eq (i : Fin 151) (e : E48) :
    (JInt*KInt.transpose) e i=evaluated i e := by
  classical
  rw [Matrix.mul_apply]
  change (∑ x : V48,JInt e x*row i x)=_
  change (∑ x : Fin 48 × (Mode × MatEntry),JInt e x*row i x)=_
  rw [Fintype.sum_prod_type]
  unfold evaluated
  apply Finset.sum_congr rfl
  intro s _
  rw [Fintype.sum_prod_type,sum_modes]
  simp [JInt,Decomposition.jacobianColumn_eq,ite_mul,Finset.sum_ite_eq',
    Finset.sum_ite_eq]

/-! Use the exact integral tensor identity for the 141 orbit directions.
Only the ten genuinely transverse directions require numerical Jacobian
evaluation. No modular zero check is used for the characteristic-zero product. -/

private theorem sum_ite_tensor (P : Prop) [Decidable P] (a b c : MatEntry) :
    (∑ s : Fin 48, if P then dps48Int.u s a * dps48Int.v s b * dps48Int.w s c else 0) =
      if P then 16 * matrixMultiplicationEntry Int a b c else 0 := by
  by_cases h : P
  · simp only [if_pos h]
    exact dps48Int_scaled_solves a b c
  · simp [h]

/-- The three vertex matrix-unit derivatives cancel on the exact scaled
matrix multiplication tensor, without evaluating the original factor table. -/
private theorem vertex_integral_kernel (g : Fin 3) (i j : Vertex) (a b c : MatEntry) :
    (∑ s : Fin 48,
      (dps48Int.v s b * dps48Int.w s c *
          dps48Int.vertexUnitCoefficient g i j s .u a.1 a.2 +
       dps48Int.u s a * dps48Int.w s c *
          dps48Int.vertexUnitCoefficient g i j s .v b.1 b.2 +
       dps48Int.u s a * dps48Int.v s b *
          dps48Int.vertexUnitCoefficient g i j s .w c.1 c.2)) = 0 := by
  fin_cases g
  · calc
      _ = (∑ s : Fin 48,
          (if a.1 = j then dps48Int.u s (i,a.2) * dps48Int.v s b * dps48Int.w s c else 0) -
          (if c.1 = i then dps48Int.u s a * dps48Int.v s b * dps48Int.w s (j,c.2) else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases ha : a.1 = j <;> by_cases hc : c.1 = i <;>
          simp [Decomposition.vertexUnitCoefficient, ha, hc] <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_ite_tensor, sum_ite_tensor, sub_eq_zero]
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        rcases c with ⟨c₁,c₂⟩
        simp only [matrixMultiplicationEntry, Prod.fst, Prod.snd]
        split_ifs <;> simp_all <;> omega
  · calc
      _ = (∑ s : Fin 48,
          (if b.1 = j then dps48Int.u s a * dps48Int.v s (i,b.2) * dps48Int.w s c else 0) -
          (if a.2 = i then dps48Int.u s (a.1,j) * dps48Int.v s b * dps48Int.w s c else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hb : b.1 = j <;> by_cases ha : a.2 = i <;>
          simp [Decomposition.vertexUnitCoefficient, ha, hb] <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_ite_tensor, sum_ite_tensor, sub_eq_zero]
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        rcases c with ⟨c₁,c₂⟩
        simp only [matrixMultiplicationEntry, Prod.fst, Prod.snd]
        split_ifs <;> simp_all <;> omega
  · calc
      _ = (∑ s : Fin 48,
          (if c.2 = j then dps48Int.u s a * dps48Int.v s b * dps48Int.w s (c.1,i) else 0) -
          (if b.2 = i then dps48Int.u s a * dps48Int.v s (b.1,j) * dps48Int.w s c else 0)) := by
        apply Finset.sum_congr rfl
        intro s _
        by_cases hc : c.2 = j <;> by_cases hb : b.2 = i <;>
          simp [Decomposition.vertexUnitCoefficient, hb, hc] <;> ring
      _ = 0 := by
        rw [Finset.sum_sub_distrib, sum_ite_tensor, sum_ite_tensor, sub_eq_zero]
        rcases a with ⟨a₁,a₂⟩
        rcases b with ⟨b₁,b₂⟩
        rcases c with ⟨c₁,c₂⟩
        simp only [matrixMultiplicationEntry, Prod.fst, Prod.snd]
        split_ifs <;> simp_all <;> omega

/-- Every original integral orbit row is an exact kernel direction. Term
scalings cancel termwise; vertex directions use the original tensor identity. -/
theorem orbit_evaluated_zero (i : Fin 151) (hi : i.val < 141) (e : E48) :
    evaluated i e = 0 := by
  obtain ⟨a,b,c⟩ := e
  let g := Orbit.DPS48.directions ⟨i.val,hi⟩
  simp only [evaluated, row, dif_pos hi, Orbit.DPS48.rowInt]
  change (∑ s : Fin 48,
    (dps48Int.v s b * dps48Int.w s c * Orbit.coefficient dps48Int g (s,.u,a) +
     dps48Int.u s a * dps48Int.w s c * Orbit.coefficient dps48Int g (s,.v,b) +
     dps48Int.u s a * dps48Int.v s b * Orbit.coefficient dps48Int g (s,.w,c))) = 0
  by_cases hg : g.val < 48
  · simp only [Orbit.coefficient, if_pos hg]
    exact vertex_integral_kernel _ _ _ a b c
  · apply Finset.sum_eq_zero
    intro s _
    simp only [Orbit.coefficient, if_neg hg]
    ring

/-- The same integral product, using an explicitly supplied decoded row.
The indices, factors, term order and arithmetic are unchanged. -/
def evaluatedDense (v : Array Int) (e : E48) : Int :=
  ∑ s : Fin 48,
    (dps48Int.v s e.2.1 * dps48Int.w s e.2.2 *
        v.getD (variableNumber 48 (s,.u,e.1)).val 0 +
     dps48Int.u s e.1 * dps48Int.w s e.2.2 *
        v.getD (variableNumber 48 (s,.v,e.2.1)).val 0 +
     dps48Int.u s e.1 * dps48Int.v s e.2.1 *
        v.getD (variableNumber 48 (s,.w,e.2.2)).val 0)

section
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

private theorem decoded_product_0 :
    ∀ e : E48, evaluatedDense Decoded.vector0 e = 0 := by
  decide +kernel

private theorem decoded_product_1 :
    ∀ e : E48, evaluatedDense Decoded.vector1 e = 0 := by
  decide +kernel

private theorem decoded_product_2 :
    ∀ e : E48, evaluatedDense Decoded.vector2 e = 0 := by
  decide +kernel

private theorem decoded_product_3 :
    ∀ e : E48, evaluatedDense Decoded.vector3 e = 0 := by
  decide +kernel

private theorem decoded_product_4 :
    ∀ e : E48, evaluatedDense Decoded.vector4 e = 0 := by
  decide +kernel

private theorem decoded_product_5 :
    ∀ e : E48, evaluatedDense Decoded.vector5 e = 0 := by
  decide +kernel

private theorem decoded_product_6 :
    ∀ e : E48, evaluatedDense Decoded.vector6 e = 0 := by
  decide +kernel

private theorem decoded_product_7 :
    ∀ e : E48, evaluatedDense Decoded.vector7 e = 0 := by
  decide +kernel

private theorem decoded_product_8 :
    ∀ e : E48, evaluatedDense Decoded.vector8 e = 0 := by
  decide +kernel

private theorem decoded_product_9 :
    ∀ e : E48, evaluatedDense Decoded.vector9 e = 0 := by
  decide +kernel

/-- All ten cached rows are first identified with the original decoder. -/
theorem dense_evaluated_zero (i : Fin 10) : ∀ e : E48, evaluatedDense (dense i) e = 0 := by
  fin_cases i
  · change ∀ e : E48, evaluatedDense (dense (0 : Fin 10)) e = 0
    rw [decoded_binding_0]
    exact decoded_product_0
  · change ∀ e : E48, evaluatedDense (dense (1 : Fin 10)) e = 0
    rw [decoded_binding_1]
    exact decoded_product_1
  · change ∀ e : E48, evaluatedDense (dense (2 : Fin 10)) e = 0
    rw [decoded_binding_2]
    exact decoded_product_2
  · change ∀ e : E48, evaluatedDense (dense (3 : Fin 10)) e = 0
    rw [decoded_binding_3]
    exact decoded_product_3
  · change ∀ e : E48, evaluatedDense (dense (4 : Fin 10)) e = 0
    rw [decoded_binding_4]
    exact decoded_product_4
  · change ∀ e : E48, evaluatedDense (dense (5 : Fin 10)) e = 0
    rw [decoded_binding_5]
    exact decoded_product_5
  · change ∀ e : E48, evaluatedDense (dense (6 : Fin 10)) e = 0
    rw [decoded_binding_6]
    exact decoded_product_6
  · change ∀ e : E48, evaluatedDense (dense (7 : Fin 10)) e = 0
    rw [decoded_binding_7]
    exact decoded_product_7
  · change ∀ e : E48, evaluatedDense (dense (8 : Fin 10)) e = 0
    rw [decoded_binding_8]
    exact decoded_product_8
  · change ∀ e : E48, evaluatedDense (dense (9 : Fin 10)) e = 0
    rw [decoded_binding_9]
    exact decoded_product_9

end

theorem exact_checks : ∀ i : Fin 151,∀ e : E48,evaluated i e=0 := by
  intro i e
  by_cases hi : i.val < 141
  · exact orbit_evaluated_zero i hi e
  · let j : Fin 10 := ⟨i.val - 141, by omega⟩
    have h : evaluated i e = evaluatedDense (dense j) e := by
      simp only [evaluated, row, dif_neg hi, transverse, evaluatedDense, j]
    exact h.trans (dense_evaluated_zero j e)

theorem kernel_product : JInt*KInt.transpose=0 := by
  ext e i
  exact (evaluated_eq i e).trans (exact_checks i e)

theorem rational_product :
    JInt.map (Int.castRingHom Rat)*(KInt.transpose.map (Int.castRingHom Rat))=0 := by
  have h := congrArg (fun M : Matrix E48 (Fin 151) Int =>
    M.map (Int.castRingHom Rat)) kernel_product
  simpa only [Matrix.map_mul,Matrix.map_zero] using h

theorem scaled_rank_le : (JInt.map (Int.castRingHom Rat)).rank≤2153 := by
  classical
  let A := JInt.map (Int.castRingHom Rat)
  let B := KInt.transpose.map (Int.castRingHom Rat)
  have hB : B.rank=151 := by
    change (KInt.transpose.map (Int.castRingHom Rat)).rank=151
    rw [← Matrix.transpose_map,Matrix.rank_transpose,rank_rat]
  have hAB : A*B=0 := rational_product
  -- The image of the 151 independent integral directions lies in
  -- the actual rational Jacobian kernel. Use rank-nullity directly.
  have hsub : LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    apply LinearMap.mem_ker.mpr
    change A.mulVec (B.mulVec v)=0
    rw [Matrix.mulVec_mulVec,hAB,Matrix.zero_mulVec]
  have hle : B.rank ≤ Module.finrank Rat (LinearMap.ker A.mulVecLin) :=
    Submodule.finrank_mono hsub
  have hdim : A.rank+Module.finrank Rat (LinearMap.ker A.mulVecLin)=2304 := by
    have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have hc : Fintype.card V48=2304 := by decide +kernel
    simpa only [Matrix.rank,Module.finrank_pi,hc] using h
  rw [hB] at hle
  change A.rank≤2153
  omega

theorem scaled_rank_eq : (JInt.map (Int.castRingHom Rat)).rank=2153 :=
  le_antisymm scaled_rank_le scaled_jacobian_rank_rat_ge

end Brent.Paper2.ActualJacobianKernel

namespace Brent.Paper2

theorem jacScale_ne_zero (x : V48) : jacScale x≠0 := by
  obtain ⟨s,m,a⟩ := x
  cases m <;> norm_num [jacScale]

theorem dps48_jacobian_rank_rat :
    Module.finrank Rat (Submodule.span Rat (Set.range
      (fun x : V48 => fun e : E48 =>
        (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2)))=2153 := by
  apply le_antisymm _ dps48_jacobian_rank_rat_ge
  have hle : Submodule.span Rat (Set.range actualJacobian.col)≤
      Submodule.span Rat (Set.range (JInt.map (Int.castRingHom Rat)).col) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    let S := Submodule.span Rat (Set.range (JInt.map (Int.castRingHom Rat)).col)
    have hx : (JInt.map (Int.castRingHom Rat)).col x∈S :=
      Submodule.subset_span ⟨x,rfl⟩
    rw [scaled_column_eq] at hx
    have hy := S.smul_mem (jacScale x)⁻¹ hx
    simpa [actualJacobian,Matrix.col,smul_smul,inv_mul_cancel₀ (jacScale_ne_zero x)]
      using hy
  have h := Submodule.finrank_mono hle
  rw [← Matrix.rank_eq_finrank_span_cols,ActualJacobianKernel.scaled_rank_eq] at h
  exact h

theorem dps48_actual_jacobian_rank : actualJacobian.rank=2153 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  exact dps48_jacobian_rank_rat

theorem dps48_tangent_dimension_rat :
    Module.finrank Rat (LinearMap.ker (differential (dps48 Rat)))=151 :=
  nullity_of_rank _ dps48_jacobian_rank_rat

end Brent.Paper2
