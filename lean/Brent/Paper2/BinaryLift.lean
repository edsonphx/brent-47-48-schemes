import Brent.Paper2.BinaryLift.AT47.Steps
import Brent.Paper2.BinaryLift.AT47.Pivot
import Brent.Paper2.BinaryLift.AT47.Cover
import Brent.Paper2.BinaryLift.AT47.Order
import Brent.Paper2.BinaryLift.KM47.Steps
import Brent.Paper2.BinaryLift.KM47.Pivot
import Brent.Paper2.BinaryLift.KM47.Cover
import Brent.Paper2.BinaryLift.KM47.Order
import Brent.Paper2.BinaryLift.C3.Steps
import Brent.Paper2.BinaryLift.C3.Pivot
import Brent.Paper2.BinaryLift.C3.Cover
import Brent.Paper2.BinaryLift.C3.Order
import Brent.Paper2.BinaryLift.C4.Steps
import Brent.Paper2.BinaryLift.C4.Pivot
import Brent.Paper2.BinaryLift.C4.Cover
import Brent.Paper2.BinaryLift.C4.Order
import Brent.Paper2.BinaryLift.C5.Steps
import Brent.Paper2.BinaryLift.C5.Pivot
import Brent.Paper2.BinaryLift.C5.Cover
import Brent.Paper2.BinaryLift.C5.Order
import Brent.Paper2.BinaryLift.Gamma47B.Steps
import Brent.Paper2.BinaryLift.Gamma47B.Pivot
import Brent.Paper2.BinaryLift.Gamma47B.Cover
import Brent.Paper2.BinaryLift.Gamma47B.Order
import Brent.Paper2.Rank.Binary
import Brent.EmbeddingDimension

namespace Brent.Paper2
open Brent.PackedRank

open scoped BigOperators

private theorem aug_steps (p : BinaryPoint) :
    ∀ i, checkStep 2 (augmentedOriginal p) (augmentedTrace p) i = true := by
  cases p <;> first
  | exact aug_at47_steps
  | exact aug_km47_steps
  | exact aug_c3_steps
  | exact aug_c4_steps
  | exact aug_c5_steps
  | exact aug_gamma47B_steps

private theorem aug_pivot (p : BinaryPoint) :
    ∀ i, checkPivot 2 (augmentedTrace p) i = true := by
  cases p <;> first
  | exact aug_at47_pivot
  | exact aug_km47_pivot
  | exact aug_c3_pivot
  | exact aug_c4_pivot
  | exact aug_c5_pivot
  | exact aug_gamma47B_pivot

private theorem aug_cover (p : BinaryPoint) :
    ∀ i, checkCover (augmentedTrace p) i = true := by
  cases p <;> first
  | exact aug_at47_cover
  | exact aug_km47_cover
  | exact aug_c3_cover
  | exact aug_c4_cover
  | exact aug_c5_cover
  | exact aug_gamma47B_cover

private theorem aug_order (p : BinaryPoint) :
    ∀ i, checkOrder (augmentedTrace p) i = true := by
  cases p <;> first
  | exact aug_at47_order
  | exact aug_km47_order
  | exact aug_c3_order
  | exact aug_c4_order
  | exact aug_c5_order
  | exact aug_gamma47B_order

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
