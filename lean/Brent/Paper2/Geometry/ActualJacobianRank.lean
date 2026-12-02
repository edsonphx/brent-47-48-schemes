import Brent.Paper2.Geometry.ActualJacobianKernelData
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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem steps : ∀ i : Fin 151,checkStep 3 original trace i=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem pivots : ∀ i : Fin 151,checkPivot 3 trace i=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem cover : ∀ i : Fin 151,checkCover trace i=true := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem order : ∀ i : Fin 150,checkOrder trace i=true := by decide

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

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem exact_checks : ∀ i : Fin 151,∀ e : E48,evaluated i e=0 := by decide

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
    have hc : Fintype.card V48=2304 := by decide
    simpa only [Matrix.rank,Module.finrank_pi,hc] using h
  rw [hB] at hle
  change A.rank≤2153
  omega

theorem scaled_rank_eq : (JInt.map (Int.castRingHom Rat)).rank=2153 :=
  le_antisymm scaled_rank_le scaled_jacobian_rank_rat_ge

end Brent.Paper2.ActualJacobianKernel

namespace Brent.Paper2

/-- Actual rational Jacobian, in the original ordered coordinates. -/
def actualJacobian : Matrix E48 V48 Rat :=
  fun e x => (dps48 Rat).jacobianColumn x e.1 e.2.1 e.2.2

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
