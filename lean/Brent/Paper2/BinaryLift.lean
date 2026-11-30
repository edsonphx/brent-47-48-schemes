import Brent.Paper2.RankChecks
import Brent.EmbeddingDimension

/-! The characteristic-two obstruction is attached to the original binary
tables. Its augmented column is F(p)/2, not an arbitrary nonzero vector.
The certificate is for non-membership in the actual Jacobian image.
The all-ramified local-ring consequence is a separate step. -/
namespace Brent.Paper2
open Brent.PackedRank
open scoped BigOperators

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def residualInt (p : BinaryPoint) (e : EquationIndex Vertex) : Int :=
  (binaryInt p).entry e.1 e.2.1 e.2.2 -
    matrixMultiplicationEntry Int e.1 e.2.1 e.2.2

def halfResidual (p : BinaryPoint) (e : EquationIndex Vertex) : Int :=
  residualInt p e / 2

theorem residual_even (p : BinaryPoint) (e : EquationIndex Vertex) :
    (2 : Int) ∣ residualInt p e := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  have h := binary_solves p e.1 e.2.1 e.2.2
  change ((binaryInt p).map (Int.castRingHom (ZMod 2))).entry _ _ _ = _ at h
  rw [Decomposition.entry_map] at h
  unfold residualInt
  push_cast
  rw [h]
  unfold matrixMultiplicationEntry
  split_ifs <;> simp

theorem residual_twice (p : BinaryPoint) (e : EquationIndex Vertex) :
    residualInt p e = 2 * halfResidual p e := by
  unfold halfResidual
  obtain ⟨a,ha⟩ := residual_even p e
  rw [ha]
  omega

def residualRow (p : BinaryPoint) : SparseRow.Row :=
  SparseRow.ofIndexed (fun i : Fin 4096 => (i.val,halfResidual p (equationNumber.symm i)))

theorem residualRow_coeff (p : BinaryPoint) (e : EquationIndex Vertex) :
    SparseRow.coefficient (equationNumber e).val (residualRow p) =
      halfResidual p e := by
  rw [residualRow,SparseRow.coefficient_ofIndexed]
  simp only [Fin.val_inj]
  simp

def augmentedOriginal (p : BinaryPoint) (i : Fin 2257) : SparseRow.Row :=
  if h : i.val < 2256 then binaryOriginal p ⟨i.val,h⟩ else residualRow p

def augmentedTrace (p : BinaryPoint) : Trace 2257 4096 2118 :=
  build 2 (augmentedOriginal p)

private theorem aug_steps (p : BinaryPoint) :
    ∀ i, checkStep 2 (augmentedOriginal p) (augmentedTrace p) i = true := by
  cases p <;> decide

private theorem aug_pivot (p : BinaryPoint) :
    ∀ i, checkPivot 2 (augmentedTrace p) i = true := by
  cases p <;> decide

private theorem aug_cover (p : BinaryPoint) :
    ∀ i, checkCover (augmentedTrace p) i = true := by
  cases p <;> decide

private theorem aug_order (p : BinaryPoint) :
    ∀ i, checkOrder (augmentedTrace p) i = true := by
  cases p <;> decide

def jacobianImage (p : BinaryPoint) :
    Submodule (ZMod 2) (EquationIndex Vertex → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun x : Variable Vertex Term47 =>
    fun e : EquationIndex Vertex => (binary p).jacobianColumn x e.1 e.2.1 e.2.2))

def obstruction (p : BinaryPoint) (e : EquationIndex Vertex) : ZMod 2 :=
  halfResidual p e

theorem residual_not_in_image (p : BinaryPoint) : obstruction p ∉ jacobianImage p := by
  intro hbad
  have hr := rank_of_checks (p := 2) (by decide) equationNumber
    (augmentedOriginal p) (augmentedTrace p) (aug_steps p) (aug_pivot p)
    (aug_cover p) (order_of_checks _ (aug_order p))
  have hle : Submodule.span (ZMod 2) (Set.range (fun i : Fin 2257 =>
      SparseRow.decode (K := ZMod 2) (fun e : EquationIndex Vertex =>
        (equationNumber e).val) (augmentedOriginal p i))) ≤ jacobianImage p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases h : i.val < 2256
    · let j : Fin 2256 := ⟨i.val,h⟩
      have he : SparseRow.decode (K := ZMod 2) (fun e : EquationIndex Vertex =>
          (equationNumber e).val) (augmentedOriginal p i) =
          (fun e : EquationIndex Vertex => (binary p).jacobianColumn
            ((variableNumber 47).symm j) e.1 e.2.1 e.2.2) := by
        funext e
        simp only [augmentedOriginal,dif_pos h,binaryOriginal,SparseRow.decode,
          sparseJacobianColumn_correct]
        exact (jacobianColumn_cast (binaryInt p) _ e).symm
      rw [he]
      exact Submodule.subset_span ⟨(variableNumber 47).symm j,rfl⟩
    · have he : SparseRow.decode (K := ZMod 2) (fun e : EquationIndex Vertex =>
          (equationNumber e).val) (augmentedOriginal p i) = obstruction p := by
        funext e
        simp [augmentedOriginal,h,SparseRow.decode,residualRow_coeff,obstruction]
      rwa [he]
  have h := Submodule.finrank_mono hle
  rw [hr] at h
  change 2118 ≤ Module.finrank (ZMod 2) (jacobianImage p) at h
  unfold jacobianImage at h
  rw [binary_jacobian_rank] at h
  omega

/-- A genuine lift with these prescribed residues has its half-residual in the
Jacobian image. The exact cubic expansion, not a numerical finite difference,
supplies the equation. -/
theorem mod4_lift_implies_membership (p : BinaryPoint)
    (d : Decomposition Int Vertex Term47)
    (h : (((binaryInt p).line d 2).map (Int.castRingHom (ZMod 4))).Solves) :
    obstruction p ∈ jacobianImage p := by
  let v := d.map (Int.castRingHom (ZMod 2))
  have he (e : EquationIndex Vertex) :
      obstruction p e = -(binary p).jacobianEntry v e.1 e.2.1 e.2.2 := by
    have h4 := h e.1 e.2.1 e.2.2
    rw [Decomposition.entry_map] at h4
    have hdiv : (4 : Int) ∣ ((binaryInt p).line d 2).entry e.1 e.2.1 e.2.2 -
        matrixMultiplicationEntry Int e.1 e.2.1 e.2.2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mp
      push_cast
      rw [h4]
      unfold matrixMultiplicationEntry
      split_ifs <;> simp
    rcases hdiv with ⟨z,hz⟩
    rw [Decomposition.entry_line] at hz
    have hr := residual_twice p e
    unfold residualInt at hr
    have htwo : (2 : Int) ∣ halfResidual p e +
        (binaryInt p).jacobianEntry d e.1 e.2.1 e.2.2 := by
      refine ⟨z - (binaryInt p).quadraticEntry d e.1 e.2.1 e.2.2 -
        2 * d.entry e.1 e.2.1 e.2.2, ?_⟩
      norm_num at hz
      omega
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr htwo
    push_cast at hzero
    have hmap : ((binaryInt p).jacobianEntry d e.1 e.2.1 e.2.2 : ZMod 2) =
        (binary p).jacobianEntry v e.1 e.2.1 e.2.2 := by
      simp [Decomposition.jacobianEntry,binary,v,Decomposition.map,Int.cast_sum]
    rw [hmap] at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hv : (fun e : EquationIndex Vertex => (binary p).jacobianEntry v e.1 e.2.1 e.2.2)
      ∈ jacobianImage p := by
    have hsum : (fun e : EquationIndex Vertex => (binary p).jacobianEntry v e.1 e.2.1 e.2.2) =
        ∑ x : Variable Vertex Term47, v.coordinates x •
          (fun e : EquationIndex Vertex => (binary p).jacobianColumn x e.1 e.2.1 e.2.2) := by
      funext e
      simp [Decomposition.jacobianEntry_eq_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hsum]
    exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _
      _ (Submodule.subset_span ⟨x,rfl⟩)
  rw [show obstruction p = -(fun e : EquationIndex Vertex =>
      (binary p).jacobianEntry v e.1 e.2.1 e.2.2) from funext he]
  exact Submodule.neg_mem _ hv

theorem no_prescribed_mod4_lift (p : BinaryPoint) :
    ¬ ∃ d : Decomposition Int Vertex Term47,
      (((binaryInt p).line d 2).map (Int.castRingHom (ZMod 4))).Solves := by
  rintro ⟨d,hd⟩
  exact residual_not_in_image p (mod4_lift_implies_membership p d hd)

theorem binary_localDimension_le_139 (p : BinaryPoint) :
    ringKrullDim (BinaryLocalRing p) ≤ 139 := by
  simpa [BinaryLocalRing,variable_count_47,binary_jacobian_rank] using
    pointLocalDimension_le (binary p) (binary_solves p)

end Brent.Paper2
