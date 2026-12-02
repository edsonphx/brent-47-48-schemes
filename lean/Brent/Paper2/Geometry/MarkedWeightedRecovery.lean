import Brent.Paper2.Geometry.MarkedCanonicalSlices
import Brent.Paper2.Spectral.Marked.Recover0
import Brent.Paper2.Spectral.Marked.Recover1

/-! Weighted recovery at the original rational mark. Both ordered
reference frames and all coefficient identities retain their original
definitions; the local cover construction is independent of this data. -/
namespace Brent.Paper2.Geometry.AbsoluteRecoveredFactors
open AbsoluteMarkedSpectra MarkedSpectral
open scoped BigOperators
noncomputable section

def refUnitMark (g : Fin 2) : (M Rat)ˣ :=
  if g=0 then refUnit0 else refUnit1

theorem refUnitMark_val (g : Fin 2) :
    (refUnitMark g : M Rat)=refMark g := by
  fin_cases g <;> rfl

def weight (g : Fin 2) (s : Fin 8) : Rat :=
  if g=0 then weight0 s else weight1 s

theorem weight_ne (g : Fin 2) (s : Fin 8) : weight g s≠0 := by
  fin_cases g
  · exact weight0_nonzero s
  · exact weight1_nonzero s

theorem marked_weighted_entries : ∀ (g : Fin 2) (s k : Fin 8),
    (((↑(eigenUnit g)⁻¹ : M Rat)*markSlice g k*
      (↑(refUnitMark g)⁻¹ : M Rat)*(eigenUnit g : M Rat)) s s *
      weight g s = factor g .u s k) ∧
    ((↑(eigenUnit g)⁻¹ : M Rat)*(refUnitMark g : M Rat)) s k *
      (weight g s)⁻¹ = factor g .w s k := by
  intro g s k
  fin_cases g
  · have hs : slice0 k=B0*Matrix.diagonal (fun t => a0 t k)*C0 := by
      ext i j
      exact (Spectral.diagonal_factor_expansion B0 C0 (fun t => a0 t k) i j).symm
    have h := Spectral.ReferenceFrame.weighted_entries
      eigenUnit0 refUnit0 weightUnit0 C0 ref0_factor (fun t => a0 t k) s k
    change
      ((BInv0*(B0*Matrix.diagonal (fun t => a0 t k)*C0)*refInv0*B0) s s *
        weight0 s = a0 s k) ∧
      (BInv0*ref0) s k*(weight0 s)⁻¹=c0 s k at h
    rw [← hs] at h
    exact h
  · have hs : slice1 k=B1*Matrix.diagonal (fun t => a1 t k)*C1 := by
      ext i j
      exact (Spectral.diagonal_factor_expansion B1 C1 (fun t => a1 t k) i j).symm
    have h := Spectral.ReferenceFrame.weighted_entries
      eigenUnit1 refUnit1 weightUnit1 C1 ref1_factor (fun t => a1 t k) s k
    change
      ((BInv1*(B1*Matrix.diagonal (fun t => a1 t k)*C1)*refInv1*B1) s s *
        weight1 s = a1 s k) ∧
      (BInv1*ref1) s k*(weight1 s)⁻¹=c1 s k at h
    rw [← hs] at h
    exact h

end
end Brent.Paper2.Geometry.AbsoluteRecoveredFactors

namespace Brent.Paper2.Geometry.AbsoluteOrderedRecovery
open AbsoluteMarkedSpectra MarkedSpectral
noncomputable section

def markedV (g : Fin 2) : (M Rat)ˣ := if g=0 then refUnit0 else refUnit1

end
end Brent.Paper2.Geometry.AbsoluteOrderedRecovery
