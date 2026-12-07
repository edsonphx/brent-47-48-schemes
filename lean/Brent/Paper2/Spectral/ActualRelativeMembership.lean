import Brent.Paper2.Spectral.RelativeIdeal
import Brent.Paper2.Residual.RationalAnchorCoefficient

/-! Coefficients of the nine relative ideal memberships at the actual
rational anchor. The selected columns are fixed by the archive. A
formal change of normal coordinates does not alter the resulting
coefficient matrix. The remaining geometric input is a formal
invariant-graph chart, not an additional determinant hypothesis. -/
namespace Brent.Paper2.Spectral.ActualRelativeMembership
open MvPowerSeries
open Residual.RationalAnchor
open RelativeIdeal
open scoped BigOperators

def selectedJac (g : Fin 9) : Matrix (Fin 64) (Fin 46) Rat :=
  (J (group g)).submatrix id spectralCols

def markedL (g : Fin 9) : Matrix (Fin 64) (Fin 46) Rat :=
  selectedJac g*inverse (pivot (group g))

theorem selected_pivot (g : Fin 9) :
    (selectedJac g).submatrix spectralRows id=pivot (group g) := by
  rw [pivot,Nonlinear.Receiving.cache_eq]
  rfl

theorem pivot_inverse_eq (g : Fin 9) :
    inverse (pivot (group g))=(pivot (group g))⁻¹ := by
  unfold inverse Nonlinear.Receiving.inv
  rw [Nonlinear.Receiving.cache_eq]
  exact Residual.InverseReplay.certified_eq_nonsing _ (pivot_nonzero g)

theorem markedL_eq (g : Fin 9) :
    markedL g=selectedJac g*((selectedJac g).submatrix spectralRows id)⁻¹ := by
  rw [markedL,selected_pivot,pivot_inverse_eq]

theorem group_residual_eq (g : Fin 9) :
    Qgroup g=H g (group g)-markedL g*(H g (group g)).submatrix spectralRows id := by
  simp [Qgroup,markedL,selectedJac,Nonlinear.Receiving.cache_eq]

variable {σ : Type} [Fintype σ] [DecidableEq σ]
abbrev S (σ : Type) := MvPowerSeries (σ ⊕ Fin 46) Rat

/-- The actual membership and its marked coefficient, from an
all-orders graph chart. The normal-coordinate matrix may depend on
the chart; its unit determinant is the only requirement. -/
theorem exact_at_anchor (g : Fin 9) (f : Fin 64 → S σ)
    (B : Matrix (Fin 46) (Fin 46) Rat)
    (hB : IsUnit B.det)
    (hzero : ∀ i, Ambient.NormalSlice.restrict (f i)=0)
    (hJac : normalJac f=selectedJac g*B) :
    ∃ L : Matrix (Fin 64) (Fin 46) (S σ),
      f=L.mulVec (f ∘ spectralRows) ∧ L.map constantCoeff=markedL g := by
  have hp : (normalJac f).submatrix spectralRows id=pivot (group g)*B := by
    rw [hJac,← selected_pivot]
    ext i j
    rfl
  have hunit : IsUnit ((normalJac f).submatrix spectralRows id).det := by
    rw [hp,Matrix.det_mul]
    exact (pivot_nonzero g).isUnit.mul hB
  obtain ⟨L,hL,hm⟩ := exact_membership f spectralRows hzero hunit
  refine ⟨L,hL,?_⟩
  rw [markedL_eq]
  apply normal_change (selectedJac g) B spectralRows hB
  · rw [selected_pivot]
    exact (pivot_nonzero g).isUnit
  · rw [← hJac]
    exact hm

/-- Pull membership back to a completed physical local ring, keeping
the characteristic-zero marked coefficient binding. The graph chart
is allowed to use an auxiliary formal parameter space. -/
theorem pullback {R : Type} [CommRing R] (g : Fin 9)
    (mark : R →+* Rat) (φ : S σ →+* R)
    (hmark : mark.comp φ=constantCoeff)
    (f : Fin 64 → S σ)
    (B : Matrix (Fin 46) (Fin 46) Rat)
    (hB : IsUnit B.det)
    (hzero : ∀ i, Ambient.NormalSlice.restrict (f i)=0)
    (hJac : normalJac f=selectedJac g*B) :
    ∃ L : Matrix (Fin 64) (Fin 46) R,
      (∀ i, φ (f i)=L.mulVec (fun j => φ (f (spectralRows j))) i) ∧
        L.map mark=markedL g := by
  obtain ⟨L,hL,hm⟩ := exact_at_anchor g f B hB hzero hJac
  refine ⟨L.map φ,?_,?_⟩
  · intro i
    have h := congrArg φ (congrFun hL i)
    simpa [Matrix.mulVec,dotProduct,Matrix.map_apply,Function.comp_apply,map_sum,map_mul] using h
  · ext i j
    have h := congrFun (congrFun hm i) j
    have hh := DFunLike.congr_fun hmark (L i j)
    change mark (φ (L i j))=constantCoeff (L i j) at hh
    exact hh.trans h

end Brent.Paper2.Spectral.ActualRelativeMembership
