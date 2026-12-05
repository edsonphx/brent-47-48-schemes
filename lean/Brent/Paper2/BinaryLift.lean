import Brent.Paper2.BinaryLift.DualCertificates.AT47
import Brent.Paper2.BinaryLift.DualCertificates.KM47
import Brent.Paper2.BinaryLift.DualCertificates.C3
import Brent.Paper2.BinaryLift.DualCertificates.C4
import Brent.Paper2.BinaryLift.DualCertificates.C5
import Brent.Paper2.BinaryLift.DualCertificates.Gamma47B
import Brent.Paper2.Rank.Binary
import Brent.EmbeddingDimension

namespace Brent.Paper2
open scoped BigOperators

def jacobianImage (p : BinaryPoint) :
    Submodule (ZMod 2) (EquationIndex Vertex → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun x : Variable Vertex Term47 =>
    fun e : EquationIndex Vertex => (binary p).jacobianColumn x e.1 e.2.1 e.2.2))

def obstruction (p : BinaryPoint) (e : EquationIndex Vertex) : ZMod 2 :=
  halfResidual p e

private def checkedMask : BinaryPoint → Nat
  | .at47 => BinaryLift.DualCertificates.AT47.mask
  | .km47 => BinaryLift.DualCertificates.KM47.mask
  | .c3 => BinaryLift.DualCertificates.C3.mask
  | .c4 => BinaryLift.DualCertificates.C4.mask
  | .c5 => BinaryLift.DualCertificates.C5.mask
  | .gamma47B => BinaryLift.DualCertificates.Gamma47B.mask

private theorem checked_dual (p : BinaryPoint) :
    ∀ i, dualCheck p (checkedMask p) i = true := by
  cases p
  · exact BinaryLift.DualCertificates.AT47.checked
  · exact BinaryLift.DualCertificates.KM47.checked
  · exact BinaryLift.DualCertificates.C3.checked
  · exact BinaryLift.DualCertificates.C4.checked
  · exact BinaryLift.DualCertificates.C5.checked
  · exact BinaryLift.DualCertificates.Gamma47B.checked

private theorem checked_residual (p : BinaryPoint) :
    residualCheck p (checkedMask p) = true := by
  cases p
  · exact BinaryLift.DualCertificates.AT47.residual_checked
  · exact BinaryLift.DualCertificates.KM47.residual_checked
  · exact BinaryLift.DualCertificates.C3.residual_checked
  · exact BinaryLift.DualCertificates.C4.residual_checked
  · exact BinaryLift.DualCertificates.C5.residual_checked
  · exact BinaryLift.DualCertificates.Gamma47B.residual_checked

theorem residual_not_in_image (p : BinaryPoint) : obstruction p ∉ jacobianImage p := by
  intro hbad
  let ell := dualFunctional (checkedMask p)
  have hle : jacobianImage p ≤ LinearMap.ker ell := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact LinearMap.mem_ker.mpr
      (dual_jacobian_zero p (checkedMask p) (checked_dual p) x)
  have hz : ell (obstruction p) = 0 := LinearMap.mem_ker.mp (hle hbad)
  have ho : ell (obstruction p) = 1 := of_decide_eq_true (checked_residual p)
  exact zero_ne_one (hz.symm.trans ho)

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
