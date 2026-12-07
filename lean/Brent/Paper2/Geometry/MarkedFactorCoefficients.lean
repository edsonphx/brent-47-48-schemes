import Brent.Paper2.Geometry.MarkedWeightedRecovery

/-! The original rational normalization of every ordered marked
factor. Its finite certificates use the exact weighted reference
identities and raw frame bindings, independently of the local cover. -/
namespace Brent.Paper2.Geometry.AbsoluteAnchoredFactors
open scoped BigOperators
open Core AbsoluteAggregates AbsoluteMarkedSpectra
open AbsoluteOrderedRecovery
noncomputable section

def weight (g : Fin 2) (s : Fin 8) : Rat :=
  if g=0 then MarkedSpectral.weight0 s else MarkedSpectral.weight1 s

theorem weight_ne (g : Fin 2) (s : Fin 8) : weight g s ≠ 0 := by
  fin_cases g
  · exact MarkedSpectral.weight0_nonzero s
  · exact MarkedSpectral.weight1_nonzero s

def markedCoeffs (g : Fin 2) : M Rat := fun k s =>
  ((↑(eigenUnit g)⁻¹ : M Rat) *
    (markSlice g k * (↑(markedV g)⁻¹ : M Rat)) *
    (eigenUnit g : M Rat)) s s

/-- The original rational normalization of the recovered ordered factors. -/
def markCandidate (g : Fin 2) (s : Fin 8) : Mode → Fin 8 → Rat
  | .u, i => weight g s * (MarkedSpectral.frame0 * markedCoeffs g) i s
  | .v, i => (MarkedSpectral.frame1 * (eigenUnit g : M Rat)) i s
  | .w, i => (weight g s)⁻¹ *
      (((↑(eigenUnit g)⁻¹ : M Rat)*(markedV g : M Rat))*
        MarkedSpectral.frame2.transpose) s i

theorem markCandidate_eq (g : Fin 2) (s : Fin 8) (m : Mode) (i : Fin 8) :
    markCandidate g s m i = ActualCore.markFactor (slot g s m i) := by
  rw [← MarkedSpectral.raw_factor_binding g m s i]
  cases m with
  | u =>
    have hw (k : Fin 8) :
        weight g s * markedCoeffs g k s = MarkedSpectral.factor g .u s k := by
      have h : markedCoeffs g k s * weight g s =
          MarkedSpectral.factor g .u s k := by
        simpa only [markedCoeffs,weight,markedV,
          AbsoluteRecoveredFactors.weight,AbsoluteRecoveredFactors.refUnitMark,mul_assoc]
          using (AbsoluteRecoveredFactors.marked_weighted_entries g s k).1
      simpa only [mul_comm] using h
    change weight g s * (∑ k : Fin 8, MarkedSpectral.frame0 i k * markedCoeffs g k s) =
      ∑ k : Fin 8, MarkedSpectral.frame0 i k * MarkedSpectral.factor g .u s k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      weight g s * (MarkedSpectral.frame0 i k * markedCoeffs g k s) =
          MarkedSpectral.frame0 i k * (weight g s * markedCoeffs g k s) := by ring
      _ = _ := by rw [hw k]
  | v =>
    change (MarkedSpectral.frame1 * (eigenUnit g : M Rat)) i s =
      MarkedSpectral.frame1.mulVec (MarkedSpectral.factor g .v s) i
    fin_cases g <;> rfl
  | w =>
    have hw (k : Fin 8) :
        (weight g s)⁻¹ * ((↑(eigenUnit g)⁻¹ : M Rat) * (markedV g : M Rat)) s k =
          MarkedSpectral.factor g .w s k := by
      simpa only [weight,markedV,AbsoluteRecoveredFactors.weight,
        AbsoluteRecoveredFactors.refUnitMark,mul_comm]
        using (AbsoluteRecoveredFactors.marked_weighted_entries g s k).2
    change (weight g s)⁻¹ *
        (∑ k : Fin 8, ((↑(eigenUnit g)⁻¹ : M Rat) * (markedV g : M Rat)) s k *
          MarkedSpectral.frame2 i k) =
      ∑ k : Fin 8, MarkedSpectral.frame2 i k * MarkedSpectral.factor g .w s k
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    calc
      (weight g s)⁻¹ *
          (((↑(eigenUnit g)⁻¹ : M Rat) * (markedV g : M Rat)) s k *
            MarkedSpectral.frame2 i k) =
        MarkedSpectral.frame2 i k * ((weight g s)⁻¹ *
          ((↑(eigenUnit g)⁻¹ : M Rat) * (markedV g : M Rat)) s k) := by ring
      _ = _ := by rw [hw k]

theorem mark_0u : ∀ s i : Fin 8,
    markCandidate 0 s .u i =
      ActualCore.markFactor (slot 0 s .u i) :=
  fun s i => markCandidate_eq 0 s .u i

theorem mark_0v : ∀ s i : Fin 8,
    markCandidate 0 s .v i =
      ActualCore.markFactor (slot 0 s .v i) :=
  fun s i => markCandidate_eq 0 s .v i

theorem mark_0w : ∀ s i : Fin 8,
    markCandidate 0 s .w i =
      ActualCore.markFactor (slot 0 s .w i) :=
  fun s i => markCandidate_eq 0 s .w i

theorem mark_1u : ∀ s i : Fin 8,
    markCandidate 1 s .u i =
      ActualCore.markFactor (slot 1 s .u i) :=
  fun s i => markCandidate_eq 1 s .u i

theorem mark_1v : ∀ s i : Fin 8,
    markCandidate 1 s .v i =
      ActualCore.markFactor (slot 1 s .v i) :=
  fun s i => markCandidate_eq 1 s .v i

theorem mark_1w : ∀ s i : Fin 8,
    markCandidate 1 s .w i =
      ActualCore.markFactor (slot 1 s .w i) :=
  fun s i => markCandidate_eq 1 s .w i

end
end Brent.Paper2.Geometry.AbsoluteAnchoredFactors
