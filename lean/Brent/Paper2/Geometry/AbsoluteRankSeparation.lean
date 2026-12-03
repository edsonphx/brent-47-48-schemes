import Brent.Paper2.Geometry.AbsoluteDivisorSpecialization

/-! Transport the actual receiver rank obstruction through the raw
mode frames. The separating minor in relative coordinates need not
retain its row and column indices under an invertible basis change.
Its nonvanishing implies existence of a raw order-five minor, while
every raw order-five minor vanishes on the compatible family. -/
namespace Brent.Paper2.Geometry.AbsoluteRankSeparation
open scoped BigOperators
open Nonlinear Residual
open RelativeFrame RelativeTransport
open AbsoluteGraphDescent AbsoluteRawDescent
open AbsoluteTransverseImage
open RegularAt

section Linear
variable {E : Type*} [Field E] [DecidableEq E]

def redoMatrix (P B : RelativeFrame.M (K:=E)) : Matrix (Fin 8) (Fin 8) E :=
  fun i j => if i.val<4 then
    if j.val<4 then if i=j then 1 else 0
    else -P (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)
  else if j.val<4 then 0 else B (Fin.ofNat 4 i.val) (Fin.ofNat 4 j.val)

theorem redo_matrix (P : RelativeFrame.M (K:=E)) (B : (RelativeFrame.M (K:=E))ˣ)
    (T : Full (R:=E)) :
    redo P B T=redoMatrix P (B : RelativeFrame.M (K:=E))*T := by
  ext i j
  fin_cases i <;>
    simp [redo,redoMatrix,stack,top,bottom,upperRight,lowerRight,firstHalf,secondHalf,
      lo,hi,Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ] <;> ring

/-- This is an explicit left multiplication reconstructing the original
relative flattening; no rank can be lost by the graph descent. -/
theorem relative_rank_le (b : Receiving.GraphBase E)
    (B : (RelativeFrame.M (K:=E))ˣ) (hB : (B : RelativeFrame.M (K:=E))=lowerGraph b)
    (T : Full (R:=E)) : T.rank≤(undoReceiver b T).rank := by
  have he : T=sliceMatrix*(redoMatrix (graphMatrix b) (B : RelativeFrame.M (K:=E))*
      undoReceiver b T) := by
    rw [← redo_matrix (graphMatrix b) B,undoReceiver,undoField_unit b B hB,redo_undo]
    exact (change_unchange T).symm
  calc
    T.rank = (sliceMatrix*(redoMatrix (graphMatrix b) (B : RelativeFrame.M (K:=E))*
      undoReceiver b T)).rank := congrArg Matrix.rank he
    _ ≤ (redoMatrix (graphMatrix b) (B : RelativeFrame.M (K:=E))*undoReceiver b T).rank :=
      Matrix.rank_mul_le_right _ _
    _ ≤ (undoReceiver b T).rank := Matrix.rank_mul_le_right _ _

/-- Tensor product on the actual flattened 64-column ordering. -/
def tensorColumns (A B : Matrix (Fin 8) (Fin 8) E) : Matrix (Fin 64) (Fin 64) E :=
  fun i j => A (colPair i).1 (colPair j).1 * B (colPair i).2 (colPair j).2

theorem tensorColumns_mul (A B C D : Matrix (Fin 8) (Fin 8) E) :
    tensorColumns A B*tensorColumns C D=tensorColumns (A*C) (B*D) := by
  ext i j
  simp only [Matrix.mul_apply,tensorColumns]
  calc
    _ = ∑ k : Fin 8 × Fin 8,
      (A (colPair i).1 k.1 * B (colPair i).2 k.2) *
        (C k.1 (colPair j).1 * D k.2 (colPair j).2) := by
      apply Fintype.sum_equiv columnEquiv
      intro k
      rfl
    _ = (∑ k : Fin 8,A (colPair i).1 k * C k (colPair j).1) *
        (∑ k : Fin 8,B (colPair i).2 k * D k (colPair j).2) := by
      rw [Fintype.sum_prod_type,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      ring

theorem tensorColumns_one :
    tensorColumns (1 : Matrix (Fin 8) (Fin 8) E) 1=1 := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [tensorColumns,Matrix.one_apply]
  · have h' : colPair i≠colPair j := fun e => h (columnEquiv.injective e)
    by_cases h₁ : (colPair i).1=(colPair j).1
    · have h₂ : (colPair i).2≠(colPair j).2 :=
        fun e => h' (Prod.ext h₁ e)
      simp [tensorColumns,Matrix.one_apply,h,h₂]
    · simp [tensorColumns,Matrix.one_apply,h,h₁]

theorem tensorColumns_unit (A B : Matrix (Fin 8) (Fin 8) E)
    (hA : IsUnit A) (hB : IsUnit B) : IsUnit (tensorColumns A B) := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  exact ⟨⟨tensorColumns (a : Matrix (Fin 8) (Fin 8) E) b,
    tensorColumns (↑a⁻¹) (↑b⁻¹),
    by rw [tensorColumns_mul,Units.mul_inv,Units.mul_inv,tensorColumns_one],
    by rw [tensorColumns_mul,Units.inv_mul,Units.inv_mul,tensorColumns_one]⟩,rfl⟩

theorem rank_le_of_raw (A T s r c : E) (U : Full (R:=E))
    [CharZero E]
    (hf : IsUnit (OriginalFrames.frame0 (OriginalFrames.graphModuli A T s r c)))
    (hg : IsUnit (rightFrame (OriginalFrames.graphModuli A T s r c)))
    (hw : ∀ j, weight A T s r c j≠0) : U.rank≤(raw A T s r c U).rank := by
  let v := OriginalFrames.graphModuli A T s r c
  let L := hf.unit
  let R := hg.unit
  let W : Matrix (Fin 64) (Fin 64) E := Matrix.diagonal (weight A T s r c)
  let Wi : Matrix (Fin 64) (Fin 64) E := Matrix.diagonal (fun j => (weight A T s r c j)⁻¹)
  have hWi : W*Wi=1 := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [W,Wi,Matrix.diagonal_mul,Matrix.one_apply,hw]
    · simp [W,Wi,Matrix.diagonal_mul,Matrix.one_apply,h]
  have hraw : raw A T s r c U=(L : Matrix (Fin 8) (Fin 8) E)*U*W*(R : Matrix (Fin 64) (Fin 64) E) := by
    rw [hf.unit_spec,hg.unit_spec]
    unfold raw ungauge W
    rw [Matrix.mul_assoc (OriginalFrames.frame0 _) U]
  have hrec : (↑L⁻¹ : Matrix (Fin 8) (Fin 8) E)*raw A T s r c U*
      (↑R⁻¹ : Matrix (Fin 64) (Fin 64) E)*Wi=U := by
    rw [hraw]
    calc
      _ = ((↑L⁻¹ : Matrix (Fin 8) (Fin 8) E)*(L : Matrix (Fin 8) (Fin 8) E))*
          U*W*((R : Matrix (Fin 64) (Fin 64) E)*(↑R⁻¹ : Matrix (Fin 64) (Fin 64) E))*Wi := by
        noncomm_ring
      _ = U := by
        rw [Units.inv_mul,Units.mul_inv,one_mul,mul_one,Matrix.mul_assoc,hWi,mul_one]
  calc
    U.rank = ((↑L⁻¹ : Matrix (Fin 8) (Fin 8) E)*raw A T s r c U*
      (↑R⁻¹ : Matrix (Fin 64) (Fin 64) E)*Wi).rank := congrArg Matrix.rank hrec.symm
    _ ≤ (raw A T s r c U).rank :=
      (Matrix.rank_mul_le_left _ _).trans
        ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))

end Linear

section Actual
open AbsoluteDivisorBinding
local notation "b" => RelativeTarget.base
local notation "b₀" => Receiving.anchorBase

theorem unit_of_regular_matrix {n : Nat}
    {A : Matrix (Fin n) (Fin n) RelativeTarget.K}
    {A₀ : Matrix (Fin n) (Fin n) Rat}
    (h : MatAt RelativeTarget.ctx A A₀) (h₀ : A₀.det≠0) :
    IsUnit A := by
  obtain ⟨M,he,hm⟩ := matrix_lift RelativeTarget.ctx h
  have hd : IsUnit M.det := RelativeTarget.ctx.unit _ (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hm]
    exact h₀)
  have hu := ((Matrix.isUnit_iff_isUnit_det _).mpr hd).map
    (RingHom.mapMatrix RelativeTarget.ctx.emb)
  simpa only [RingHom.mapMatrix_apply,he] using hu

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem anchor_frame_units :
    (OriginalFrames.frame0 (OriginalFrames.graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)).det≠0 ∧
    (OriginalFrames.frame1 (OriginalFrames.graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)).det≠0 ∧
    (OriginalFrames.frame2 (OriginalFrames.graphModuli b₀.A b₀.T b₀.s b₀.r b₀.c)).det≠0 := by
  constructor
  · decide +kernel
  constructor <;> decide +kernel

theorem map_unit_matrix {n : Nat} (A : Matrix (Fin n) (Fin n) RelativeTarget.K)
    (h : IsUnit A) : IsUnit (A.map fieldMap) :=
  h.map (RingHom.mapMatrix fieldMap)

theorem reference_frame0_unit : IsUnit (OriginalFrames.frame0
    (OriginalFrames.graphModuli referenceBase.A referenceBase.T
      referenceBase.s referenceBase.r referenceBase.c)) := by
  have h := map_unit_matrix _ (unit_of_regular_matrix frame0_regular anchor_frame_units.1)
  rw [frame0_natural] at h
  exact h

theorem reference_frame1_unit : IsUnit (OriginalFrames.frame1
    (OriginalFrames.graphModuli referenceBase.A referenceBase.T
      referenceBase.s referenceBase.r referenceBase.c)) := by
  have h := map_unit_matrix _ (unit_of_regular_matrix frame1_regular anchor_frame_units.2.1)
  rw [frame1_natural] at h
  exact h

theorem reference_frame2_unit : IsUnit (OriginalFrames.frame2
    (OriginalFrames.graphModuli referenceBase.A referenceBase.T
      referenceBase.s referenceBase.r referenceBase.c)) := by
  have h := map_unit_matrix _ (unit_of_regular_matrix frame2_regular anchor_frame_units.2.2)
  rw [frame2_natural] at h
  exact h

theorem transpose_unit {n : Nat} (A : Matrix (Fin n) (Fin n) K) (h : IsUnit A) :
    IsUnit A.transpose := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_transpose]
  exact (Matrix.isUnit_iff_isUnit_det _).mp h

theorem reference_right_unit : IsUnit (rightFrame
    (OriginalFrames.graphModuli referenceBase.A referenceBase.T
      referenceBase.s referenceBase.r referenceBase.c)) :=
  tensorColumns_unit _ _ (transpose_unit _ reference_frame1_unit)
    (transpose_unit _ reference_frame2_unit)

theorem reference_weight_nonzero (j : Fin 64) :
    weight referenceBase.A referenceBase.T referenceBase.s referenceBase.r referenceBase.c j≠0 := by
  have h₀ : ∀ j : Fin 64, weight b₀.A b₀.T b₀.s b₀.r b₀.c j≠0 := by decide
  obtain ⟨x,hx,hm⟩ := weight_regular j
  have hx' : x≠0 := by
    intro h
    apply h₀ j
    rw [← hm,h,map_zero]
  have hn : weight b.A b.T b.s b.r b.c j≠0 := by
    rw [← hx]
    exact fun h => hx' (RelativeTarget.ctx.inj (by simpa using h))
  have h := fun h : fieldMap (weight b.A b.T b.s b.r b.c j)=0 =>
    hn (fieldMap.injective (by simpa using h))
  rw [weight_natural] at h
  exact h

noncomputable def graphUnit : (RelativeFrame.M (K:=K))ˣ :=
  (map_unit_matrix _ (lowerGraph_unit_of_regular RelativeTarget.ctx b
    (matrix_mul RelativeTarget.ctx lowerFrame_regular graph_regular))).unit

theorem graphUnit_val : (graphUnit : RelativeFrame.M (K:=K))=lowerGraph referenceBase := by
  unfold graphUnit
  rw [IsUnit.unit_spec,lowerGraph_natural]
  rfl

theorem transverse_rank : 5≤(AbsoluteAggregates.flatten Centries).rank := by
  have h : 5≤(relative 0).rank := by
    by_contra hn
    exact relative_minor (Census.Minors.det_submatrix_eq_zero _
      ActualReceiverMinor.rows ActualReceiverMinor.cols (by omega))
  have h₁ := relative_rank_le referenceBase graphUnit graphUnit_val (relative 0)
  have h₂ := rank_le_of_raw referenceBase.A referenceBase.T referenceBase.s referenceBase.r
    referenceBase.c (Cphysical 0) reference_frame0_unit reference_right_unit reference_weight_nonzero
  unfold Centries
  rw [flatten_entries]
  exact h.trans (h₁.trans h₂)

theorem raw_separator :
    ∃ p : AbsoluteAggregates.P, p∈Bideal ∧ p∉Cideal := by
  obtain ⟨i,j,h⟩ := Census.Minors.exists_minor_ne_zero _ transverse_rank
  refine ⟨AbsoluteAggregates.fiveMinor i j, Bminor_zero i j,?_⟩
  intro hp
  change Cmap (AbsoluteAggregates.fiveMinor i j)=0 at hp
  rw [Cmap,AbsoluteAggregates.eval_fiveMinor] at hp
  exact h hp

/-- The actual relative receiver minor supplies the strictness of the
absolute image inclusion. Inclusion itself still uses the nonlinear
source and vertical differential in AbsoluteDivisorSpecialization. -/
theorem strict_absolute_of_inclusion (h : Cideal≤Bideal) : Cideal<Bideal := by
  obtain ⟨p,hB,hC⟩ := raw_separator
  apply lt_of_le_of_ne h
  intro he
  exact hC (he.symm ▸ hB)

end Actual
end Brent.Paper2.Geometry.AbsoluteRankSeparation
