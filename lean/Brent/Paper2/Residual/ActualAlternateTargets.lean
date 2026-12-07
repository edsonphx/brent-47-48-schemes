import Brent.Paper2.Residual.ActualCanonicalAlgebra

/-! The four actual alternate targets differ from the canonical
ones by a common right factor. The lower coefficient matrix is
the actual lower-row table restricted to the selected coordinate
pair. No fitted matrix from the anchor is used. -/
namespace Brent.Paper2.Residual.ActualAlternateTargets
open scoped BigOperators
open Nonlinear
open RelativeSourceSubstitution (K ctx)
open RelativeGraphSource (referenceBase reference_marked)
open RelativeFrame RelativeTransport
open ActualTargetBinding
open ActualGroupReferences (M)
open ActualTargetWordAlgebra
open ActualCanonicalAlgebra
open RationalAnchor (I mode)
open ActualTargetPencils (physical_flat)
open RelativeMovingFrames (lowerChange)
noncomputable section
local notation "β" => referenceBase

def selected (p : Fin 2) (i j : I) : Prop :=
  (i.val%4)/2=p.val ∨ (j.val%4)/2=p.val

def lowerCoefficients (p : Fin 2) : Matrix (Fin 4) (Fin 4) K :=
  fun h l => if h.val/2=l.val/2 then
    OriginalTotal.lowerRow β.A β.T β.c h
      (Fin.ofNat 4 (2*p.val+l.val%2)) else 0

theorem lower_selected (p : Fin 2) (h : Fin 4) (i j : I)
    (hp : selected p i j) :
    OriginalTotal.lower β.A β.T β.c h i j=
      ∑ l : Fin 4, lowerCoefficients p h l*
        Spectral.CanonicalTargets.E p l i j := by
  fin_cases p <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [selected] at hp <;>
    simp [OriginalTotal.lower,lowerCoefficients,Spectral.CanonicalTargets.E,
      Fin.sum_univ_succ,Fin.ofNat]

theorem upper_canonical (h : Fin 4) :
    OriginalTotal.upper β.physical h=
      (PhysicalSource.sourceDen β.physical)⁻¹ •
        Spectral.CanonicalTargets.H β.A β.T β.s β.r h := by
  have hden := PhysicalSource.sourceDen_flip β.physical
  ext i j
  by_cases hg : (i.val/4+j.val/4)%2=h.val/2
  · by_cases hi : i.val<4
    · simp [OriginalTotal.upper,PhysicalSource.graded,PhysicalSource.H,
        Spectral.CanonicalTargets.H,hg,hi,Matrix.smul_apply,smul_eq_mul,
        PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
        PhysicalSource.flipT,Spectral.CanonicalTargets.base,
        Receiving.GraphBase.physical,OriginalTotal.physicalBase,
        div_eq_mul_inv,mul_comm]
    · simp [OriginalTotal.upper,PhysicalSource.graded,PhysicalSource.H,
        Spectral.CanonicalTargets.H,hg,hi,Matrix.smul_apply,smul_eq_mul,hden,
        PhysicalSource.Hpoly,PhysicalSource.H0,PhysicalSource.H1,
        PhysicalSource.flip,PhysicalSource.flipT,Spectral.CanonicalTargets.base,
        Receiving.GraphBase.physical,OriginalTotal.physicalBase,
        div_eq_mul_inv,mul_comm]
  · simp [OriginalTotal.upper,PhysicalSource.graded,Spectral.CanonicalTargets.H,
      hg,Matrix.smul_apply]

def upperCorrection (p : Fin 2) : Matrix (Fin 4) (Fin 4) K :=
  -(graphMatrix β*lowerCoefficients p)
def lowerCorrection (p : Fin 2) : Matrix (Fin 4) (Fin 4) K :=
  lowerChange K*lowerGraph β*lowerCoefficients p

def sliceCoefficients (p : Fin 2) : M K :=
  fun k l =>
    if k.val<4 then
      if l.val<4 then if k=l then (PhysicalSource.sourceDen β.physical)⁻¹ else 0
      else upperCorrection p (Fin.ofNat 4 k.val) (Fin.ofNat 4 l.val)
    else if l.val<4 then 0
    else lowerCorrection p (Fin.ofNat 4 k.val) (Fin.ofNat 4 l.val)

/-- The full physical tensor on either selected alternate row pair
has the canonical upper slices and the four coordinate selectors,
with the actual common first-mode coefficient matrix. -/
theorem physical_selected (p : Fin 2) (k i j : I) (hp : selected p i j) :
    physicalTotal k i j=
      ∑ l : I, sliceCoefficients p k l*
        Spectral.CanonicalTargets.allSlices β.A β.T β.s β.r p l i j := by
  have h := congrFun (congrFun physical_flat k) (RelativeFrameAt.entryIndex i j)
  have hl (l : Fin 4) := lower_selected p l i j hp
  have hh (l : Fin 4) := congrFun (congrFun (upper_canonical l) i) j
  fin_cases k <;>
    simp [full,RelativeFrameAt.entryIndex_left,RelativeFrameAt.entryIndex_right,
      change_entry,stack,upperTensor,lowerTensor,flatten,Matrix.sub_apply,
      Matrix.mul_apply,Matrix.add_apply,Fin.sum_univ_succ,Fin.ofNat,
      Matrix.smul_apply,smul_eq_mul,hh,hl,lowerChange] at h <;>
    rw [h] <;>
    simp [sliceCoefficients,upperCorrection,lowerCorrection,
      Spectral.CanonicalTargets.allSlices,Matrix.neg_apply,Matrix.mul_apply,
      Fin.sum_univ_succ,Fin.ofNat,lowerChange] <;> ring

def canonicalIndex (g : Fin 9) : Fin 5 := Fin.ofNat 5 (g.val-4)
def pairIndex (g : Fin 9) : Fin 2 := Fin.ofNat 2 (g.val-5)

def commonRight (g : Fin 9) : M K :=
  fun i j => sliceCoefficients (pairIndex g) j
    (Spectral.CanonicalTargets.colOrder i)

/-- The common right factor is a consequence of the actual physical
total, including its graph shift and the fixed sliceChange. -/
theorem alternate_pencil (g : Fin 9) (hg : 5≤g.val) (k : Fin 4) :
    fieldY g k=
      Spectral.CanonicalTargets.target β.A β.T β.s β.r (canonicalIndex g) k*
        commonRight g := by
  ext i j
  -- Expand the actual fixed rows. Only the selected coordinate pair survives.
  fin_cases g <;> norm_num at hg <;> fin_cases k <;>
    simp [fieldY,sourceW,ActualGroupFrames.fixed,RationalAnchor.W,mode,
      Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,canonicalIndex,pairIndex,commonRight,
      Spectral.CanonicalTargets.target,Spectral.CanonicalTargets.alternate,
      Spectral.CanonicalTargets.colOrder,Fin.sum_univ_succ,Fin.ofNat] <;>
    simp (disch := decide) [physical_selected,selected,Fin.sum_univ_succ] <;> ring

end
end Brent.Paper2.Residual.ActualAlternateTargets
